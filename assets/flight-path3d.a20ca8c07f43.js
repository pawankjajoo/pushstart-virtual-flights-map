/* Created by Pawan K Jajoo
   Copyright © 2026 Pushstart LLC. All rights reserved.

   Pushstart 3D Flight View - self-contained WebGL2 renderer. No external libraries, no tile or terrain requests.
   Globe: ray-traced per pixel (perfect sphere at any zoom) with sun lighting, city lights, atmosphere and a
   two-level texture (global + high-detail local window) painted from the page's bundled Natural Earth geometry. */
(function(){
  'use strict';
  const RAD=Math.PI/180,DEG=180/Math.PI,R=6371,FT=.0003048,NM=1.852,FOV=40*RAD;
  const clamp=(x,a,b)=>Math.max(a,Math.min(b,x));
  const lerp=(a,b,t)=>a+(b-a)*t;
  const smooth=t=>{t=clamp(t,0,1);return t*t*(3-2*t);};
  const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
  const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
  const add=(a,b)=>[a[0]+b[0],a[1]+b[1],a[2]+b[2]];
  const sub=(a,b)=>[a[0]-b[0],a[1]-b[1],a[2]-b[2]];
  const mul=(a,s)=>[a[0]*s,a[1]*s,a[2]*s];
  const len=a=>Math.hypot(a[0],a[1],a[2]);
  const norm=a=>{const l=len(a)||1;return [a[0]/l,a[1]/l,a[2]/l];};
  const unit=(lat,lon)=>{const a=lat*RAD,b=lon*RAD,c=Math.cos(a);return [c*Math.cos(b),c*Math.sin(b),Math.sin(a)];};
  const toLL=v=>{const n=norm(v);return [Math.asin(clamp(n[2],-1,1))*DEG,Math.atan2(n[1],n[0])*DEG];};
  const arc=(a,b)=>Math.atan2(len(cross(a,b)),dot(a,b)); // radians between unit vectors
  const slerp=(a,b,f)=>{const w=arc(a,b);if(w<1e-9)return a.slice();const s=Math.sin(w),k0=Math.sin((1-f)*w)/s,k1=Math.sin(f*w)/s;return [a[0]*k0+b[0]*k1,a[1]*k0+b[1]*k1,a[2]*k0+b[2]*k1];};
  const wrap180=x=>((x+540)%360)-180;
  const frame=u=>{ // local east/north/up at a unit vector
    const up=u;let east=norm(cross([0,0,1],up));if(!isFinite(east[0])||len(cross([0,0,1],up))<1e-9)east=[0,1,0];
    return {east,north:cross(up,east),up};
  };
  // Altitude ramp (feet) shared with the 2D legend spirit: low teal → green → amber → rose → violet.
  const STOPS=[[0,[56,189,248]],[10000,[52,211,153]],[20000,[251,191,36]],[32000,[251,113,133]],[45000,[167,139,250]]];
  const altRGB=alt=>{let i=1;while(i<STOPS.length-1&&alt>STOPS[i][0])i++;const a=STOPS[i-1],b=STOPS[i],t=clamp((alt-a[0])/(b[0]-a[0]),0,1);return a[1].map((v,j)=>(v+(b[1][j]-v)*t)/255);};
  const cssRGB=c=>'rgb('+c.map(v=>Math.round(v*255)).join(',')+')';
  const fmtFt=ft=>!Number.isFinite(ft)?'-':ft>=18000?'FL'+String(Math.round(ft/100)).padStart(3,'0'):Math.round(ft).toLocaleString()+' ft';
  const utc=t=>{const d=new Date(t);return String(d.getUTCHours()).padStart(2,'0')+':'+String(d.getUTCMinutes()).padStart(2,'0')+'Z';};
  const esc=s=>String(s==null?'':s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
  const reduceMotion=()=>window.matchMedia&&matchMedia('(prefers-reduced-motion: reduce)').matches;

  // =========== mat4 (column-major, Float64) ===========
  const M={
    persp(fovy,aspect,n,f){const t=1/Math.tan(fovy/2),r=new Float64Array(16);r[0]=t/aspect;r[5]=t;r[10]=(f+n)/(n-f);r[11]=-1;r[14]=2*f*n/(n-f);return r;},
    look(eye,target,up){const z=norm(sub(eye,target)),x=norm(cross(up,z)),y=cross(z,x),r=new Float64Array(16);
      r[0]=x[0];r[4]=x[1];r[8]=x[2];r[1]=y[0];r[5]=y[1];r[9]=y[2];r[2]=z[0];r[6]=z[1];r[10]=z[2];
      r[12]=-dot(x,eye);r[13]=-dot(y,eye);r[14]=-dot(z,eye);r[15]=1;return {m:r,x,y,z};},
    mul(a,b){const r=new Float64Array(16);for(let i=0;i<4;i++)for(let j=0;j<4;j++){let s=0;for(let k=0;k<4;k++)s+=a[k*4+j]*b[i*4+k];r[i*4+j]=s;}return r;},
    xf(m,v){const x=v[0],y=v[1],z=v[2];return [m[0]*x+m[4]*y+m[8]*z+m[12],m[1]*x+m[5]*y+m[9]*z+m[13],m[2]*x+m[6]*y+m[10]*z+m[14],m[3]*x+m[7]*y+m[11]*z+m[15]];}
  };

  // =========== geometry cache (shared by all instances) ===========
  let GEO=null;
  function prepGeo(geo){
    if(GEO)return GEO;
    const conv=list=>list.map(f=>{
      const rings=f[1].map(src=>{const n=src.length>>1,out=new Float32Array(n*2);
        for(let i=0;i<n;i++){out[i*2]=src[i*2]*360-180;out[i*2+1]=Math.atan(Math.sinh(Math.PI*(1-2*src[i*2+1])))*DEG;}return out;});
      const b=f[0];return {rings,box:[b[0]*360-180,Math.atan(Math.sinh(Math.PI*(1-2*b[3])))*DEG,b[2]*360-180,Math.atan(Math.sinh(Math.PI*(1-2*b[1])))*DEG]};
    });
    GEO={land:conv(geo.land||[]),lakes:conv(geo.lakes||[]),states:conv(geo.states||[]),
      labels:(geo.labels||[]).map(l=>({name:l[0],lon:l[1]*360-180,lat:Math.atan(Math.sinh(Math.PI*(1-2*l[2])))*DEG,pri:l[3],city:l[4]!==0}))};
    return GEO;
  }
  const PAL={
    night:{sea:'#081626',land:'#172a3e',coast:'#3f6c92',border:'#29445e',lake:'#0a1a2c',grid:[.47,.67,.86],atm:[.28,.62,1],sky0:[.012,.02,.045],sky1:[.03,.07,.14]},
    day:{sea:'#c9dceb',land:'#f6f7f3',coast:'#8aa6ba',border:'#cfd8de',lake:'#c9dceb',grid:[.25,.42,.56],atm:[.45,.7,1],sky0:[.80,.88,.95],sky1:[.95,.97,.99]}
  };
  // Paint an equirectangular window. lonC wraps rings relative to the window centre (antimeridian-safe).
  function paint(ctx,W,H,win,pal,detail){
    const {lon0,lat0,lon1,lat1,lonC}=win,sx=W/(lon1-lon0),sy=H/(lat1-lat0);
    ctx.fillStyle=pal.sea;ctx.fillRect(0,0,W,H);
    const inWin=b=>{ if(detail){const l0=wrap180(b[0]-lonC)+lonC,l1=l0+(b[2]-b[0]);return !(b[3]<lat0||b[1]>lat1||l1<lon0||l0>lon1)||(b[2]-b[0])>300;}return true;};
    const trace=(rings,closed)=>{ctx.beginPath();
      for(const r of rings){const n=r.length>>1;let px=1e9,py=1e9,base=null;
        for(let i=0;i<n;i++){let lon=r[i*2];if(detail){lon=wrap180(lon-lonC)+lonC;if(base!==null&&Math.abs(lon-base)>180)lon+=lon<base?360:-360;base=lon;}
          const x=(lon-lon0)*sx,y=(lat1-r[i*2+1])*sy;
          if(i===0)ctx.moveTo(x,y);else if(i===n-1||Math.abs(x-px)+Math.abs(y-py)>.6)ctx.lineTo(x,y);else continue;px=x;py=y;}
        if(closed)ctx.closePath();}};
    ctx.lineJoin='round';
    ctx.fillStyle=pal.land;ctx.strokeStyle=pal.coast;ctx.lineWidth=detail?1.6:1.1;
    for(const f of GEO.land){if(!inWin(f.box))continue;trace(f.rings,true);ctx.fill('evenodd');}
    for(const f of GEO.land){if(!inWin(f.box))continue;trace(f.rings,true);ctx.stroke();}
    ctx.fillStyle=pal.lake;for(const f of GEO.lakes){if(!inWin(f.box))continue;trace(f.rings,true);ctx.fill('evenodd');}
    ctx.strokeStyle=pal.border;ctx.lineWidth=detail?1.1:.8;for(const f of GEO.states){if(!inWin(f.box))continue;trace(f.rings,false);ctx.stroke();}
  }
  // R = city lights, G = land mask. Used for the night side and ocean glint.
  function paintLights(ctx,W,H){
    ctx.fillStyle='#000';ctx.fillRect(0,0,W,H);
    const sx=W/360,sy=H/180;ctx.fillStyle='#00ff00';
    for(const f of GEO.land){ctx.beginPath();for(const r of f.rings){const n=r.length>>1;for(let i=0;i<n;i+=2){const x=(r[i*2]+180)*sx,y=(90-r[i*2+1])*sy;i?ctx.lineTo(x,y):ctx.moveTo(x,y);}ctx.closePath();}ctx.fill('evenodd');}
    ctx.globalCompositeOperation='lighter';
    for(const l of GEO.labels){if(!l.city)continue;const x=(l.lon+180)*sx,y=(90-l.lat)*sy,rad=clamp(9-l.pri,1.5,6)*W/2048;
      const g=ctx.createRadialGradient(x,y,0,x,y,rad*2.4);g.addColorStop(0,'rgba(255,0,0,.95)');g.addColorStop(.35,'rgba(170,0,0,.45)');g.addColorStop(1,'rgba(0,0,0,0)');
      ctx.fillStyle=g;ctx.fillRect(x-rad*2.4,y-rad*2.4,rad*4.8,rad*4.8);}
    ctx.globalCompositeOperation='source-over';
  }
  const TEX={};

  // =========== shaders ===========
  const HEAD='#version 300 es\nprecision highp float;\n';
  const GLOBE_VS=HEAD+`in vec2 aP;out vec2 vN;void main(){vN=aP;gl_Position=vec4(aP,0.,1.);}`;
  const GLOBE_FS=HEAD+`in vec2 vN;out vec4 o;
uniform vec3 uEye,uRight,uUp,uFwd,uSun,uAtm,uSky0,uSky1,uGrid;uniform vec2 uTan;uniform float uEyeC,uNear,uFar,uDay,uSunOn,uGridStep,uLocalOn,uLocalLonC,uTime,uLightsK;
uniform vec4 uLocalRect;uniform vec2 uShift;uniform sampler2D uGlobal,uLocal,uLights;
const float R=6371.,PI=3.14159265;
float hash(vec3 p){p=fract(p*.3183099+.1);p*=17.;return fract(p.x*p.y*p.z*(p.x+p.y+p.z));}
float noise(vec3 x){vec3 i=floor(x),f=fract(x);f=f*f*(3.-2.*f);
 return mix(mix(mix(hash(i),hash(i+vec3(1,0,0)),f.x),mix(hash(i+vec3(0,1,0)),hash(i+vec3(1,1,0)),f.x),f.y),
            mix(mix(hash(i+vec3(0,0,1)),hash(i+vec3(1,0,1)),f.x),mix(hash(i+vec3(0,1,1)),hash(i+vec3(1,1,1)),f.x),f.y),f.z);}
vec4 sampleSeam(sampler2D s,vec2 uv){float u1=fract(uv.x),u2=fract(uv.x+.5)-.5;float a=fwidth(u1),b=fwidth(u2);
 vec2 gx=vec2(a<=b?dFdx(u1):dFdx(u2),dFdx(uv.y)),gy=vec2(a<=b?dFdy(u1):dFdy(u2),dFdy(uv.y));return textureGrad(s,vec2(u1,uv.y),gx,gy);}
vec3 sky(vec3 d){
 float h=clamp(dot(d,normalize(uEye))*.5+.5,0.,1.);vec3 c=mix(uSky1,uSky0,smoothstep(.35,1.,h));
 if(uDay<.5){vec3 q=d*420.;vec3 cell=floor(q);float s=hash(cell);if(s>.9965){vec3 ctr=cell+.5+.35*(vec3(hash(cell+1.7),hash(cell+3.1),hash(cell+5.3))-.5);
  float k=smoothstep(.55,0.,length(q-ctr));c+=vec3(.75,.85,1.)*k*(s-.9965)*260.*(.6+.4*sin(uTime*1.3+s*80.));}}
 return c;}
void main(){
 vec3 d=normalize(uFwd+(vN.x-uShift.x)*uTan.x*uRight+(vN.y-uShift.y)*uTan.y*uUp);
 float b=dot(uEye,d),disc=b*b-uEyeC;
 float den=-b+sqrt(max(disc,0.));
 if(disc<0.||den<=0.||uEyeC<=0.){
  // Sky + analytic atmosphere halo around the limb.
  vec3 c=sky(d);float eyeAlt=length(uEye)-R,h=b<0.?sqrt(max(R*R-disc,0.))-R:eyeAlt;
  vec3 cp=b<0.?normalize(uEye-d*b):normalize(uEye);
  float sunK=uSunOn>.5?mix(.16,1.,smoothstep(-.28,.22,dot(cp,uSun))):1.;
  float g=exp(-max(h,0.)/(uDay>.5?140.:110.))+.35*exp(-max(h,0.)/700.);
  if(b>=0.)g*=mix(1.,.22,smoothstep(0.,.55,dot(d,normalize(uEye))));
  c=mix(c,uAtm*(uDay>.5?1.05:.9),clamp(g,0.,1.)*(uDay>.5?.55:.85)*sunK);
  o=vec4(c,1.);gl_FragDepth=1.;return;}
 float t=uEyeC/den;vec3 P=uEye+d*t,n=normalize(P);
 float lat=asin(clamp(n.z,-1.,1.)),lon=atan(n.y,n.x);
 vec2 uv=vec2(lon/(2.*PI)+.5,.5-lat/PI);
 vec3 col=sampleSeam(uGlobal,uv).rgb;vec4 L=sampleSeam(uLights,uv);
 if(uLocalOn>.5){float dl=mod(degrees(lon)-uLocalLonC+540.,360.)-180.;vec2 q=vec2((dl-uLocalRect.x)/uLocalRect.z,(uLocalRect.y-degrees(lat))/uLocalRect.w);
  if(q.x>0.&&q.x<1.&&q.y>0.&&q.y<1.){float w=smoothstep(0.,.07,min(min(q.x,1.-q.x),min(q.y,1.-q.y)));col=mix(col,texture(uLocal,q).rgb,w);}}
 float land=L.g;
 // Subtle procedural relief so land never reads as a flat fill.
 float fw=length(fwidth(n));float nz=0.,wt=0.;
 for(int i=0;i<4;i++){float f=pow(9.,float(i))*24.;float k=1.-smoothstep(.12,.45,fw*f);nz+=(noise(n*f)-.5)*k;wt+=k;}
 col*=1.+land*nz/max(wt,1.)*(uDay>.5?.12:.34);
 // Graticule
 float g=0.;if(uGridStep>0.){vec2 ll=vec2(degrees(lon),degrees(lat))/uGridStep;vec2 f=abs(fract(ll-.5)-.5)/max(fwidth(ll),1e-5);g=1.-clamp(min(f.x,f.y),0.,1.);}
 col=mix(col,uGrid,g*(uDay>.5?.16:.13));
 // Sun lighting, night lights, ocean glint
 float sd=dot(n,uSun),dayK=uSunOn>.5?smoothstep(-.10,.20,sd):1.;
 float minL=uDay>.5?.62:.52;vec3 lit=col*mix(minL,1.08,dayK);
 if(uDay<.5)lit+=vec3(1.,.72,.38)*L.r*(1.-dayK)*1.1*uSunOn*uLightsK;
 vec3 hv=normalize(uSun-d);float spec=pow(max(dot(n,hv),0.),90.)*(1.-land)*dayK*uSunOn;lit+=uAtm*spec*(uDay>.5?.12:.22);
 // Rim + aerial perspective haze
 float rim=pow(1.-max(dot(n,-d),0.),4.);lit=mix(lit,uAtm*(uDay>.5?1.:.75),rim*(uDay>.5?.35:.55));
 float hz=smoothstep(.55,1.,t/uFar);lit=mix(lit,mix(uSky1,uAtm,.35),hz*(uDay>.5?.3:.45));
 o=vec4(lit,1.);
 float ze=t*dot(d,uFwd);float zn=((uFar+uNear)*ze-2.*uFar*uNear)/((uFar-uNear)*ze);gl_FragDepth=clamp(zn*.5+.5,0.,1.);
}`;
  const LINE_VS=HEAD+`in vec4 aC,aP,aN;in float aS,aD;in vec4 aCol;
uniform mat4 uVP;uniform vec2 uRes;uniform float uW,uAS,uLift;out vec4 vCol;out float vX,vD;
vec4 pr(vec4 u){return uVP*vec4(u.xyz*(6371.+u.w*uAS+uLift),1.);}
void main(){vec4 c=pr(aC),p=pr(aP),n=pr(aN);
 float cw=max(c.w,1e-4);vec2 sc=c.xy/cw*uRes,sp=p.xy/max(p.w,1e-4)*uRes,sn=n.xy/max(n.w,1e-4)*uRes;
 vec2 d1=sc-sp,d2=sn-sc;if(length(d1)<1e-4)d1=d2;if(length(d2)<1e-4)d2=d1;vec2 dir=normalize(normalize(d1+1e-6)+normalize(d2+1e-6));
 vec2 nm=vec2(-dir.y,dir.x);c.xy+=nm*aS*uW*.5/uRes*cw;gl_Position=c;vCol=aCol;vX=aS;vD=aD;}`;
  const LINE_FS=HEAD+`in vec4 vCol;in float vX,vD;out vec4 o;uniform float uA,uMode,uDash,uDashOff;
void main(){float x=abs(vX);float a;
 if(uMode>.5)a=exp(-x*x*3.2)*.9;else a=1.-smoothstep(.55,1.,x);
 if(uDash>0.){float f=fract((vD+uDashOff)/uDash);if(f>.56)discard;}
 o=vec4(vCol.rgb,vCol.a*a*uA);}`;
  const CURT_VS=HEAD+`in vec4 aU;in float aT,aD;in vec3 aCol;uniform mat4 uVP;uniform float uAS,uLift;out float vT,vD,vAlt;out vec3 vCol;
void main(){vT=aT;vD=aD;vCol=aCol;vAlt=aU.w*aT;gl_Position=uVP*vec4(aU.xyz*(6371.+aU.w*aT*uAS+uLift*(1.-aT)),1.);}`;
  const CURT_FS=HEAD+`in float vT,vD,vAlt;in vec3 vCol;out vec4 o;uniform float uA,uStripe,uDay;
void main(){
 float body=uA*(.03+.97*pow(vT,1.9));
 float rib=0.;if(uStripe>0.){float f=abs(fract(vD/uStripe)-.5)*2.;rib=smoothstep(.94,1.,f)*.55*vT*vT;}
 float x=vAlt/10000.,dl=min(fract(x),1.-fract(x)),contour=(1.-smoothstep(0.,fwidth(x)*1.3+1e-4,dl))*step(.05,x)*.55;
 float edge=smoothstep(.955,1.,vT);
 vec3 c=vCol*(.65+.55*vT)+vec3(1.)*edge*(uDay>.5?.15:.45);
 o=vec4(c,clamp(body+(rib+contour)*uA+edge*uA*1.4,0.,1.));}`;
  const PT_VS=HEAD+`in vec4 aU;in vec4 aCol;in float aSz;uniform mat4 uVP;uniform float uAS,uPx,uLift,uMin,uMax;uniform vec3 uEye;out vec4 vCol;
void main(){vec3 p=aU.xyz*(6371.+aU.w*uAS+uLift);gl_Position=uVP*vec4(p,1.);float dist=length(p-uEye);
 gl_PointSize=clamp(aSz*uPx*clamp(900./dist,uMin,uMax),1.,256.);vCol=aCol;}`;
  const PT_FS=HEAD+`in vec4 vCol;out vec4 o;uniform float uMode;
void main(){vec2 q=gl_PointCoord*2.-1.;float r=length(q);if(r>1.)discard;float a;
 if(uMode<.5){a=smoothstep(1.,.55,r);float core=smoothstep(.45,.0,r);o=vec4(mix(vCol.rgb,vec3(1.),core*.55),vCol.a*a);return;}
 if(uMode<1.5){a=exp(-r*r*4.)*.85;o=vec4(vCol.rgb,vCol.a*a);return;}
 if(uMode>2.5){float ring=smoothstep(.62,.72,r)*(1.-smoothstep(.9,1.,r));float dotc=1.-smoothstep(.28,.38,r);o=vec4(mix(vec3(1.),vCol.rgb,dotc>0.?1.:.0),vCol.a*max(ring,dotc)*.95);if(max(ring,dotc)<.02)discard;return;}
 float dm=abs(q.x)+abs(q.y);if(dm>1.)discard;a=smoothstep(1.,.7,dm);float hole=smoothstep(.38,.5,dm);o=vec4(mix(vec3(1.),vCol.rgb,hole),vCol.a*a);}`;
  const MESH_VS=HEAD+`in vec3 aP,aNrm;uniform mat4 uVP,uM;out vec3 vN;void main(){vN=mat3(uM)*aNrm;gl_Position=uVP*uM*vec4(aP,1.);}`;
  const MESH_FS=HEAD+`in vec3 vN;out vec4 o;uniform vec3 uCol,uLight,uRimCol;uniform float uShadow;
void main(){if(uShadow>0.){o=vec4(0.,0.,0.,uShadow);return;}vec3 n=normalize(vN);if(!gl_FrontFacing)n=-n;float l=.45+.55*abs(dot(n,uLight));float rim=pow(1.-abs(dot(n,uLight)),2.);o=vec4(uCol*l+uRimCol*rim*.6,1.);}`;

  function compile(gl,vs,fs){
    const mk=(t,s)=>{const sh=gl.createShader(t);gl.shaderSource(sh,s);gl.compileShader(sh);if(!gl.getShaderParameter(sh,gl.COMPILE_STATUS))throw new Error(gl.getShaderInfoLog(sh));return sh;};
    const p=gl.createProgram();gl.attachShader(p,mk(gl.VERTEX_SHADER,vs));gl.attachShader(p,mk(gl.FRAGMENT_SHADER,fs));gl.linkProgram(p);
    if(!gl.getProgramParameter(p,gl.LINK_STATUS))throw new Error(gl.getProgramInfoLog(p));
    const u={},a={};const nu=gl.getProgramParameter(p,gl.ACTIVE_UNIFORMS);for(let i=0;i<nu;i++){const n=gl.getActiveUniform(p,i).name;u[n]=gl.getUniformLocation(p,n);}
    const na=gl.getProgramParameter(p,gl.ACTIVE_ATTRIBUTES);for(let i=0;i<na;i++){const n=gl.getActiveAttrib(p,i).name;a[n]=gl.getAttribLocation(p,n);}
    return {p,u,a};
  }

  // Low-poly airliner, local axes: x = right, y = forward, z = up. Unit ≈ half wingspan.
  function planeMesh(){
    const P=[],N=[];
    const tri=(a,b,c)=>{const n=norm(cross(sub(b,a),sub(c,a)));P.push(...a,...b,...c);N.push(...n,...n,...n);};
    const quad=(a,b,c,d)=>{tri(a,b,c);tri(a,c,d);};
    const w=.075,h=.08,f=[[0,1.02,.01],[0,-.95,.05]];
    // fuselage: octagon-ish prism with nose + tail cones
    const ring=(y,s,zc)=>[[0,y,zc+h*s],[w*s,y,zc+h*.5*s],[w*s,y,zc-h*.5*s],[0,y,zc-h*s],[-w*s,y,zc-h*.5*s],[-w*s,y,zc+h*.5*s]];
    const r1=ring(.72,1,0),r2=ring(-.62,1,0),r3=ring(-.9,.45,.04);
    for(let i=0;i<6;i++){const j=(i+1)%6;quad(r1[i],r2[i],r2[j],r1[j]);quad(r2[i],r3[i],r3[j],r2[j]);tri(f[0],r1[i],r1[j]);tri(f[1],r3[j],r3[i]);}
    // wings (swept, slight dihedral), stabilisers, fin - double-sided
    const wing=s=>{quad([s*.07,.18,-.02],[s*1,-.26,.07],[s*1,-.36,.07],[s*.07,-.18,-.02]);};
    wing(1);wing(-1);
    const tail=s=>{quad([s*.05,-.66,.02],[s*.38,-.9,.05],[s*.38,-.97,.05],[s*.05,-.86,.02]);};tail(1);tail(-1);
    quad([0,-.6,.07],[0,-.92,.42],[0,-1.0,.42],[0,-.9,.06]);
    // engines
    const eng=x=>{const e=ring(.12,.55,-.07).map(p=>[p[0]+x,p[1],p[2]]),e2=ring(-.1,.55,-.07).map(p=>[p[0]+x,p[1],p[2]]);for(let i=0;i<6;i++){const j=(i+1)%6;quad(e[i],e2[i],e2[j],e[j]);}};
    eng(.36);eng(-.36);
    return {p:new Float32Array(P),n:new Float32Array(N),count:P.length/3};
  }

  const CSS=`
.path3d{position:absolute;inset:0;z-index:1800;background:#000;color:var(--t1);overflow:hidden;contain:layout paint;font-family:'Inter',-apple-system,BlinkMacSystemFont,'Segoe UI',Roboto,sans-serif;-webkit-font-smoothing:antialiased}
.path3d[hidden]{display:none}
.path3d canvas.p3-gl{position:absolute;inset:0;width:100%;height:100%;display:block;touch-action:none;cursor:grab;outline:none}
.path3d canvas.p3-gl:active{cursor:grabbing}
.p3-glass{background:color-mix(in srgb,var(--bg3s) 70%,transparent);-webkit-backdrop-filter:blur(18px) saturate(1.5);backdrop-filter:blur(18px) saturate(1.5);border:1px solid color-mix(in srgb,var(--t1) 11%,transparent);box-shadow:0 10px 40px rgba(0,0,0,.28),inset 0 1px 0 color-mix(in srgb,#fff 7%,transparent);border-radius:16px}
.p3-labels{position:absolute;inset:0;pointer-events:none;overflow:hidden}
.p3-lbl{position:absolute;left:0;top:0;will-change:transform;white-space:nowrap;transition:opacity .25s}
.p3-tag{transform:translate(14px,-50%);padding:5px 9px 5px 8px;border-radius:9px;font-size:12px;font-weight:600;letter-spacing:.01em;display:flex;flex-direction:column;gap:1px;border-left:3px solid var(--p3c,#22d3ee)}
.p3-tag small{font-weight:500;font-size:10px;color:var(--t2);font-variant-numeric:tabular-nums}
.p3-apt{transform:translate(-50%,calc(-100% - 12px));padding:5px 10px;border-radius:10px;font:600 11px/1.15 'SF Mono',SFMono-Regular,Menlo,monospace;text-align:center}
.p3-apt small{display:block;font:500 9px/1.3 'Inter',system-ui,sans-serif;letter-spacing:.08em;text-transform:uppercase;color:var(--t2)}
.p3-apt.dep{border-bottom:2px solid #34d399}.p3-apt.arr{border-bottom:2px solid #f472b6}
.p3-wp{transform:translate(-50%,calc(-100% - 7px));font:600 9px 'SF Mono',SFMono-Regular,Menlo,monospace;color:var(--t2);padding:1px 5px;border-radius:5px;background:color-mix(in srgb,var(--bg3s) 55%,transparent)}
.p3-city{transform:translate(6px,-50%);font:500 10px 'Inter',system-ui,sans-serif;color:color-mix(in srgb,var(--t2) 85%,transparent);text-shadow:0 1px 3px color-mix(in srgb,var(--bg) 90%,transparent)}
.p3-mark{transform:translate(-50%,calc(-100% - 10px));font:600 9px/1.2 'Inter',system-ui,sans-serif;letter-spacing:.08em;text-transform:uppercase;color:var(--t2);padding:2px 6px;border-radius:6px;background:color-mix(in srgb,var(--bg3s) 60%,transparent)}
.p3-hud{position:absolute;left:16px;top:16px;width:min(380px,calc(100% - 32px));padding:14px 16px 14px;display:grid;gap:12px;z-index:3}
.p3-row{display:flex;align-items:center;gap:10px;min-width:0}
.p3-back{flex:none;display:inline-flex;align-items:center;gap:6px;height:32px;padding:0 11px 0 9px;border-radius:10px;border:1px solid color-mix(in srgb,var(--t1) 12%,transparent);background:color-mix(in srgb,var(--t1) 5%,transparent);color:var(--t1);font:500 12px 'Inter',system-ui,sans-serif;cursor:pointer;transition:background .15s,border-color .15s}
.p3-back:hover{border-color:var(--acc);background:var(--acc2)}
.p3-back svg{width:14px;height:14px}
.p3-cs{font-size:21px;font-weight:650;letter-spacing:-.02em;line-height:1;min-width:0;overflow:hidden;text-overflow:ellipsis}
.p3-chips{display:flex;gap:6px;flex-wrap:wrap;margin-left:auto;justify-content:flex-end}
.p3-chip{font:600 10px 'SF Mono',SFMono-Regular,Menlo,monospace;padding:3px 7px;border-radius:7px;background:color-mix(in srgb,var(--t1) 7%,transparent);color:var(--t2);letter-spacing:.03em}
.p3-chip.net{background:var(--acc2);color:var(--acc)}
.p3-route{display:grid;grid-template-columns:auto 1fr auto;align-items:center;gap:12px}
.p3-ap{font:650 18px 'SF Mono',SFMono-Regular,Menlo,monospace;letter-spacing:.02em}
.p3-ap small{display:block;font:500 9px 'Inter',system-ui,sans-serif;letter-spacing:.1em;text-transform:uppercase;color:var(--t2);margin-bottom:3px}
.p3-ap.r{text-align:right}
.p3-track{position:relative;height:4px;border-radius:4px;background:color-mix(in srgb,var(--t1) 12%,transparent)}
.p3-fill{position:absolute;left:0;top:0;bottom:0;border-radius:4px;background:linear-gradient(90deg,#34d399,#22d3ee);box-shadow:0 0 12px #22d3ee88;transition:width .8s cubic-bezier(.2,.8,.2,1)}
.p3-plane{position:absolute;top:50%;width:20px;height:20px;margin:-10px 0 0 -10px;color:var(--t1);transition:left .8s cubic-bezier(.2,.8,.2,1);filter:drop-shadow(0 0 6px #22d3eeaa)}
.p3-sub{display:flex;justify-content:space-between;gap:8px;font-size:11px;color:var(--t2);font-variant-numeric:tabular-nums;margin-top:-4px}
.p3-sub b{color:var(--t1);font-weight:600}
.p3-metrics{display:grid;grid-template-columns:repeat(4,1fr);gap:6px}
.p3-m{padding:8px 9px 7px;border-radius:11px;background:color-mix(in srgb,var(--t1) 5%,transparent);min-width:0}
.p3-m small{display:block;font-size:9px;letter-spacing:.09em;text-transform:uppercase;color:var(--t2);margin-bottom:3px;white-space:nowrap}
.p3-m b{display:block;font-size:15px;font-weight:620;font-variant-numeric:tabular-nums;letter-spacing:-.01em;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.p3-m i{display:block;font-style:normal;font-size:10px;color:var(--t2);font-variant-numeric:tabular-nums;margin-top:1px;white-space:nowrap}
.p3-status{display:flex;align-items:center;gap:7px;font-size:10.5px;color:var(--t2)}
.p3-dot{width:7px;height:7px;border-radius:50%;background:#34d399;box-shadow:0 0 0 0 #34d39988;animation:p3pulse 2s infinite}
.p3-status.warn .p3-dot{background:#fbbf24;animation:none}.p3-status.off .p3-dot{background:#f87171;animation:none}
@keyframes p3pulse{0%{box-shadow:0 0 0 0 #34d39977}70%{box-shadow:0 0 0 7px #34d39900}100%{box-shadow:0 0 0 0 #34d39900}}
.p3-tools{position:absolute;right:16px;top:50%;transform:translateY(-50%);display:flex;flex-direction:column;gap:4px;padding:6px;z-index:3;border-radius:14px}
.p3-tools hr{border:0;height:1px;margin:3px 4px;background:color-mix(in srgb,var(--t1) 12%,transparent)}
.p3-btn{position:relative;width:38px;height:38px;border-radius:10px;border:0;background:transparent;color:var(--t2);display:grid;place-items:center;cursor:pointer;transition:background .15s,color .15s}
.p3-btn svg{width:18px;height:18px}
.p3-btn:hover{background:color-mix(in srgb,var(--t1) 8%,transparent);color:var(--t1)}
.p3-btn[aria-pressed="true"]{background:var(--acc2);color:var(--acc)}
.p3-btn:focus-visible,.p3-back:focus-visible,.path3d canvas:focus-visible,.p3-scale input:focus-visible{outline:2px solid var(--acc);outline-offset:2px}
.p3-btn::after{content:attr(data-tip);position:absolute;right:calc(100% + 10px);top:50%;transform:translateY(-50%) translateX(4px);padding:5px 9px;border-radius:8px;background:var(--bg3s);color:var(--t1);border:1px solid var(--bdr);font:500 11px 'Inter',system-ui,sans-serif;white-space:nowrap;opacity:0;pointer-events:none;transition:opacity .15s,transform .15s;box-shadow:0 6px 20px rgba(0,0,0,.25)}
.p3-btn:hover::after{opacity:1;transform:translateY(-50%)}
.path3d{--p3prof:150px}.path3d.profmin{--p3prof:40px}
.p3-scale{position:absolute;right:16px;bottom:calc(var(--p3prof) + 26px);display:flex;align-items:center;gap:10px;padding:8px 12px;border-radius:12px;font-size:11px;color:var(--t2);z-index:3}
.p3-scale input{width:110px;accent-color:var(--acc);cursor:pointer}
.p3-scale output{min-width:34px;color:var(--t1);font-weight:600;font-variant-numeric:tabular-nums}
.p3-scale button{border:0;background:none;color:var(--acc);font:600 10px 'Inter',system-ui,sans-serif;cursor:pointer;padding:2px 4px;border-radius:5px}
.p3-scale button[aria-pressed="true"]{background:var(--acc2)}
.p3-prof{position:absolute;left:16px;right:16px;bottom:16px;height:var(--p3prof);z-index:3;padding:10px 14px 8px;display:grid;grid-template-rows:auto 1fr;gap:4px;transition:height .3s cubic-bezier(.2,.8,.2,1)}
.profmin .p3-prof canvas{opacity:0}
.p3-prof-head{display:flex;align-items:center;gap:14px;font-size:10.5px;color:var(--t2);min-width:0}
.p3-prof-head strong{font-size:11px;font-weight:600;color:var(--t1);letter-spacing:.01em}
.p3-key{display:flex;align-items:center;gap:6px;white-space:nowrap}
.p3-key i{display:inline-block;width:18px;height:3px;border-radius:3px}
.p3-key .rec{background:linear-gradient(90deg,#38bdf8,#34d399,#fbbf24,#fb7185)}
.p3-key .est{background:repeating-linear-gradient(90deg,var(--t2) 0 3px,transparent 3px 6px);opacity:.7}
.p3-key .pln{background:repeating-linear-gradient(90deg,var(--acc) 0 6px,transparent 6px 10px)}
.p3-prof-head .sp{flex:1}
.p3-min{border:0;background:none;color:var(--t2);cursor:pointer;width:24px;height:22px;border-radius:6px;display:grid;place-items:center}
.p3-min:hover{background:color-mix(in srgb,var(--t1) 8%,transparent);color:var(--t1)}
.p3-min svg{width:14px;height:14px;transition:transform .25s}.profmin .p3-min svg{transform:rotate(180deg)}
.p3-prof canvas{width:100%;height:100%;display:block;min-height:0;transition:opacity .2s;cursor:crosshair}
.p3-tip{position:absolute;z-index:5;pointer-events:none;padding:7px 10px;border-radius:10px;font-size:11px;line-height:1.35;white-space:nowrap;transform:translate(-50%,calc(-100% - 12px))}
.p3-tip b{font-weight:650}.p3-tip small{color:var(--t2)}
.p3-hint{position:absolute;left:50%;top:70px;transform:translateX(-50%);padding:8px 14px;border-radius:12px;font-size:11.5px;color:var(--t2);z-index:4;transition:opacity .6s;white-space:nowrap}
.p3-hint b{color:var(--t1);font-weight:600}
.p3-msg{position:absolute;inset:0;display:grid;place-items:center;text-align:center;padding:24px;color:var(--t2);font-size:13px;z-index:2}
.p3-fade{position:absolute;inset:0;background:#000;opacity:1;transition:opacity .9s ease;pointer-events:none;z-index:6}
.p3-fade.go{opacity:0}
.p3-card{position:absolute;z-index:7;width:250px;padding:12px 14px;display:grid;gap:8px;font-size:12px}
.p3-card h4{margin:0;font-size:16px;font-weight:650;letter-spacing:-.01em;display:flex;align-items:center;gap:8px}
.p3-card .x{position:absolute;right:8px;top:8px;width:26px;height:26px;border:0;border-radius:8px;background:none;color:var(--t2);cursor:pointer;display:grid;place-items:center}
.p3-card .x svg{width:14px;height:14px}.p3-card .x:hover{background:color-mix(in srgb,var(--t1) 8%,transparent);color:var(--t1)}
.p3-card dl{display:grid;grid-template-columns:auto 1fr;gap:3px 12px;margin:0;font-size:11px}.p3-card dt{color:var(--t2)}.p3-card dd{margin:0;font-weight:600;font-variant-numeric:tabular-nums;text-align:right}
.p3-go{border:0;border-radius:10px;padding:9px 12px;cursor:pointer;color:#fff;font:650 12px 'Inter',system-ui,sans-serif;background:linear-gradient(135deg,#06b6d4,#6366f1)}
.p3-tl{pointer-events:auto;cursor:pointer;transform:translate(10px,-50%);padding:2px 6px;border-radius:6px;font:600 10px/1.25 'SF Mono',SFMono-Regular,Menlo,monospace;color:var(--t1);background:color-mix(in srgb,var(--bg3s) calc(var(--p3lblA,.7)*100%),transparent);border-left:2px solid var(--p3c,#94a3b8);white-space:nowrap}
.p3-tl small{display:block;font:500 9px/1.25 'Inter',system-ui,sans-serif;color:var(--t2)}
.p3-tl:hover{background:var(--bg3s);z-index:2}
.p3-ap-pin{pointer-events:auto;cursor:pointer;transform:translate(-50%,calc(-100% - 8px));padding:2px 6px;border-radius:6px;font:700 9.5px 'SF Mono',SFMono-Regular,Menlo,monospace;color:var(--t1);background:color-mix(in srgb,var(--bg3s) calc(var(--p3lblA,.7)*100%),transparent);border:1px solid color-mix(in srgb,#f59e0b 55%,transparent)}
.p3-ap-pin small{font:500 8.5px 'Inter',system-ui,sans-serif;color:var(--t2);margin-left:4px}
.p3-set{position:absolute;right:72px;top:50%;transform:translateY(-50%);z-index:8;width:280px;max-height:calc(100% - 40px);overflow:auto;padding:14px;display:grid;gap:12px;font-size:11.5px}
.p3-set[hidden],.p3-helpsheet[hidden],.p3-card[hidden]{display:none}
.p3-set h5{margin:0 0 6px;font:600 10px 'Inter',system-ui,sans-serif;letter-spacing:.1em;text-transform:uppercase;color:var(--t2)}
.p3-seg{display:flex;gap:2px;padding:2px;border-radius:9px;background:color-mix(in srgb,var(--t1) 7%,transparent)}
.p3-seg button{flex:1;border:0;background:none;color:var(--t2);padding:6px 4px;border-radius:7px;font:500 11px 'Inter',system-ui,sans-serif;cursor:pointer;white-space:nowrap}
.p3-seg button[aria-pressed="true"]{background:var(--bg3s);color:var(--t1);box-shadow:0 1px 4px rgba(0,0,0,.2)}
.p3-tg{display:flex;align-items:center;justify-content:space-between;gap:10px;padding:4px 0;cursor:pointer}
.p3-tg input{appearance:none;width:32px;height:18px;border-radius:10px;background:color-mix(in srgb,var(--t1) 18%,transparent);position:relative;cursor:pointer;transition:background .15s;flex:none}
.p3-tg input::after{content:'';position:absolute;left:2px;top:2px;width:14px;height:14px;border-radius:50%;background:#fff;transition:transform .15s}
.p3-tg input:checked{background:var(--acc)}.p3-tg input:checked::after{transform:translateX(14px)}
.p3-rng{display:flex;align-items:center;gap:8px}.p3-rng input{flex:1;accent-color:var(--acc)}
.p3-mini{position:absolute;left:16px;bottom:calc(var(--p3prof) + 26px);width:176px;height:176px;border-radius:50%;z-index:3;overflow:hidden;padding:0}
.p3-mini canvas{width:100%;height:100%;display:block;border-radius:50%}
.p3-mini[hidden]{display:none}
.p3-mini button{position:absolute;bottom:10px;width:22px;height:22px;border-radius:7px;border:0;background:var(--bg3s);color:var(--t1);font:700 13px/1 'Inter',system-ui;cursor:pointer;opacity:.85}
.p3-seg.sm button{padding:3px 8px;font-size:10.5px}
.p3-rp{display:flex;align-items:center;gap:6px}
.p3-rp button.pl{width:26px;height:22px;border:0;border-radius:7px;background:var(--acc2);color:var(--acc);cursor:pointer;display:grid;place-items:center}
.p3-rp button.pl svg{width:12px;height:12px}.p3-rp button.pl:disabled{opacity:.35;cursor:default}
.p3-rp .sp{border:0;background:none;color:var(--t2);font:600 10px 'Inter',system-ui;cursor:pointer;padding:2px 5px;border-radius:5px}
.p3-rp .sp:hover{color:var(--t1)}
.p3-toast{position:absolute;left:50%;bottom:calc(var(--p3prof) + 30px);transform:translateX(-50%);z-index:9;padding:7px 14px;border-radius:10px;font-size:12px;opacity:0;transition:opacity .25s;pointer-events:none}
.p3-toast.on{opacity:1}
.p3-helpsheet{position:absolute;left:50%;top:50%;transform:translate(-50%,-50%);z-index:10;width:min(520px,calc(100% - 32px));max-height:calc(100% - 40px);overflow:auto;padding:18px 20px;font-size:12px;display:grid;gap:12px}
.p3-helpsheet h4{margin:0;font-size:16px}.p3-helpsheet table{width:100%;border-collapse:collapse}.p3-helpsheet td{padding:5px 0;border-bottom:1px solid color-mix(in srgb,var(--t1) 8%,transparent)}
.p3-helpsheet td:first-child{white-space:nowrap;padding-right:14px;color:var(--t2)}
.p3-helpsheet kbd{font:600 10px 'SF Mono',Menlo,monospace;padding:2px 6px;border-radius:5px;background:color-mix(in srgb,var(--t1) 10%,transparent);margin-right:3px}
.p3-world{display:grid;gap:10px}
.p3-world h3{margin:0;font-size:19px;font-weight:650;letter-spacing:-.02em}
.p3-world p{margin:0;color:var(--t2);font-size:11.5px;line-height:1.45}
.p3-wsearch{position:relative}
.p3-wsearch input{width:100%;box-sizing:border-box;padding:9px 12px 9px 32px;border-radius:10px;border:1px solid color-mix(in srgb,var(--t1) 14%,transparent);background:color-mix(in srgb,var(--t1) 5%,transparent);color:var(--t1);font:500 12.5px 'Inter',system-ui;outline:none}
.p3-wsearch input:focus{border-color:var(--acc)}
.p3-wsearch svg{position:absolute;left:10px;top:50%;width:14px;height:14px;transform:translateY(-50%);color:var(--t2)}
.p3-wres{display:grid;gap:2px}.p3-wres button{display:flex;justify-content:space-between;gap:8px;border:0;background:none;color:var(--t1);padding:6px 8px;border-radius:8px;cursor:pointer;font:600 11.5px 'SF Mono',Menlo,monospace;text-align:left}
.p3-wres button span{font:500 10.5px 'Inter',system-ui;color:var(--t2)}.p3-wres button:hover{background:color-mix(in srgb,var(--t1) 7%,transparent)}
.path3d.world .p3-flight,.path3d.world .p3-prof,.path3d.world .p3-mini,.path3d.world [data-flight]{display:none!important}
.path3d:not(.world) .p3-world{display:none}
.path3d.world{--p3prof:0px}
.path3d.cockpit .p3-scale{display:none}
.p3-inst{position:absolute;inset:0;width:100%;height:100%;pointer-events:none;z-index:2;display:none}
.path3d.cockpit .p3-inst{display:block}
.p3-star{flex:none;width:30px;height:30px;border-radius:9px;border:1px solid color-mix(in srgb,var(--t1) 12%,transparent);background:none;color:var(--t2);font-size:15px;line-height:1;cursor:pointer;transition:color .15s,background .15s}
.p3-star:hover{color:#fbbf24}.p3-star[aria-pressed="true"]{color:#fbbf24;background:#fbbf2422;border-color:#fbbf2466}
.p3-modes{position:absolute;left:50%;top:16px;transform:translateX(-50%);z-index:3;display:flex;gap:2px;padding:4px;border-radius:14px}
.p3-mode{display:flex;align-items:center;gap:7px;height:36px;padding:0 13px;border:0;border-radius:10px;background:none;color:var(--t2);font:600 12.5px 'Inter',system-ui,sans-serif;cursor:pointer;white-space:nowrap;transition:background .15s,color .15s}
.p3-mode svg{width:16px;height:16px}.p3-mode:hover{color:var(--t1);background:color-mix(in srgb,var(--t1) 7%,transparent)}
.p3-mode[aria-pressed="true"]{background:var(--acc2);color:var(--t1)}.p3-mode[aria-pressed="true"] svg{color:var(--acc)}
.p3-vig{position:absolute;inset:0;pointer-events:none;z-index:1;opacity:0;transition:opacity .4s;background:radial-gradient(ellipse at 50% 42%,transparent 55%,rgba(0,0,0,.45) 100%)}
.path3d.cockpit .p3-vig{opacity:1}
@media (max-width:1180px) and (min-width:761px){.p3-modes{left:auto;right:16px;transform:none}}
@media (max-width:1000px) and (min-width:761px){.p3-mode span{display:none}.p3-mode{padding:0 11px}}
@media (max-width:760px){
 .p3-set{right:10px;left:10px;width:auto;top:auto;bottom:calc(var(--p3prof) + 130px);transform:none;max-height:55%}
 .p3-mini{display:none}.p3-card{left:10px!important;right:10px;width:auto;top:auto!important;bottom:calc(var(--p3prof) + 130px)}
 .p3-hud{left:10px;top:10px;width:calc(100% - 20px);padding:10px 12px;gap:9px;border-radius:14px}
 .p3-cs{font-size:18px}.p3-ap{font-size:15px}
 .p3-metrics{gap:4px}.p3-m{padding:6px 7px 5px}.p3-m b{font-size:13px}.p3-m i{display:none}
 .path3d{--p3prof:112px}.path3d.profmin{--p3prof:40px}
 .p3-modes{top:auto;bottom:calc(var(--p3prof) + 70px);left:10px;right:10px;transform:none;justify-content:space-between}
 .p3-mode{flex:1;flex-direction:column;justify-content:center;gap:3px;height:46px;padding:0 4px;font-size:10.5px}.p3-mode svg{width:17px;height:17px}
 #p3Snap,#p3Full,.p3-scale{display:none!important}
 .p3-tools{top:auto;transform:none;right:10px;left:10px;bottom:calc(var(--p3prof) + 20px);flex-direction:row;justify-content:space-between;padding:4px;overflow-x:auto}
 .p3-tools hr{width:1px;height:auto;margin:4px 2px}
 .p3-btn{width:36px;height:36px;flex:none}.p3-btn::after{display:none}
 .p3-prof{left:10px;right:10px;bottom:10px;padding:8px 10px 6px}
 .p3-prof-head .p3-key.opt,#p3profInfo{display:none}.p3-prof-head strong{white-space:nowrap}
 .p3-hint{display:none}
}
@media (max-height:560px) and (min-width:761px){.p3-metrics{display:none}.path3d{--p3prof:96px}}
@media (prefers-reduced-motion:reduce){.p3-dot{animation:none}.p3-fill,.p3-plane,.p3-prof{transition:none}}
`;
  const ICON={
    back:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M15 18l-6-6 6-6"/></svg>',
    follow:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round"><circle cx="12" cy="12" r="3.2"/><path d="M12 2v3M12 19v3M2 12h3M19 12h3"/><circle cx="12" cy="12" r="7.5" opacity=".45"/></svg>',
    chase:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linejoin="round" stroke-linecap="round"><path d="M12 3l2 6 7 4v2l-7-2v4l2.5 2v1.5L12 19l-4.5 1.5V19L10 17v-4l-7 2v-2l7-4z"/></svg>',
    overview:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round"><circle cx="12" cy="12" r="9"/><path d="M3 12h18M12 3c2.8 3 2.8 15 0 18M12 3c-2.8 3-2.8 15 0 18"/></svg>',
    top:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M12 3v12M8 11l4 4 4-4"/><path d="M4 19h16"/></svg>',
    orbit:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round"><ellipse cx="12" cy="12" rx="9.5" ry="4"/><path d="M19 8.2l2.3-.6-.6 2.3"/><circle cx="12" cy="12" r="2"/></svg>',
    curtain:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M3 15c3-8 6-10 9-10s6 3 9 6"/><path d="M6 20v-7M9 20V9M12 20V6M15 20V7M18 20V9.5" opacity=".5"/><path d="M3 20h18"/></svg>',
    traffic:'<svg viewBox="0 0 24 24" fill="currentColor"><circle cx="6" cy="7" r="1.8"/><circle cx="17" cy="5" r="1.4"/><circle cx="13" cy="12" r="2"/><circle cx="5" cy="16" r="1.4"/><circle cx="18" cy="17" r="1.8"/></svg>',
    labels:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M4 5h16v10H9l-5 4z"/><path d="M8 9h8M8 12h5" opacity=".6"/></svg>',
    down:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"><path d="M6 9l6 6 6-6"/></svg>',
    cockpit:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M3 16c2-6 5.5-9 9-9s7 3 9 9"/><path d="M3 16h18M12 7v4M8.5 16l1.5-4h4l1.5 4"/></svg>',
    gear:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><circle cx="12" cy="12" r="3"/><path d="M19.4 15a1.7 1.7 0 0 0 .3 1.8l.1.1a2 2 0 1 1-2.8 2.8l-.1-.1a1.7 1.7 0 0 0-1.8-.3 1.7 1.7 0 0 0-1 1.5V21a2 2 0 1 1-4 0v-.1a1.7 1.7 0 0 0-1.1-1.5 1.7 1.7 0 0 0-1.8.3l-.1.1a2 2 0 1 1-2.8-2.8l.1-.1a1.7 1.7 0 0 0 .3-1.8 1.7 1.7 0 0 0-1.5-1H3a2 2 0 1 1 0-4h.1a1.7 1.7 0 0 0 1.5-1.1 1.7 1.7 0 0 0-.3-1.8l-.1-.1a2 2 0 1 1 2.8-2.8l.1.1a1.7 1.7 0 0 0 1.8.3H9a1.7 1.7 0 0 0 1-1.5V3a2 2 0 1 1 4 0v.1a1.7 1.7 0 0 0 1 1.5 1.7 1.7 0 0 0 1.8-.3l.1-.1a2 2 0 1 1 2.8 2.8l-.1.1a1.7 1.7 0 0 0-.3 1.8V9a1.7 1.7 0 0 0 1.5 1H21a2 2 0 1 1 0 4h-.1a1.7 1.7 0 0 0-1.5 1z"/></svg>',
    camera:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M4 8h3l2-3h6l2 3h3v11H4z"/><circle cx="12" cy="13" r="3.5"/></svg>',
    full:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round"><path d="M4 9V4h5M20 9V4h-5M4 15v5h5M20 15v5h-5"/></svg>',
    help:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round"><circle cx="12" cy="12" r="9"/><path d="M9.5 9.5a2.5 2.5 0 1 1 3.5 2.3c-.6.3-1 .8-1 1.5v.7M12 17h.01"/></svg>',
    play:'<svg viewBox="0 0 24 24" fill="currentColor"><path d="M7 5v14l12-7z"/></svg>',
    pause:'<svg viewBox="0 0 24 24" fill="currentColor"><path d="M7 5h4v14H7zM13 5h4v14h-4z"/></svg>',
    close:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"><path d="M6 6l12 12M18 6L6 18"/></svg>',
    search:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"><circle cx="11" cy="11" r="7"/><path d="M20 20l-4-4"/></svg>',
    plane:'<svg viewBox="0 0 24 24" fill="currentColor"><path d="M21 16v-2l-8-5V3.5a1.5 1.5 0 0 0-3 0V9l-8 5v2l8-2.5V19l-2 1.5V22l3.5-1 3.5 1v-1.5L13 19v-5.5z" transform="rotate(90 12 12)"/></svg>'
  };

  window.PSSFlightPath3D=function(options){
    if(!document.getElementById('p3css')){const st=document.createElement('style');st.id='p3css';st.textContent=CSS;document.head.appendChild(st);}
    const host=document.createElement('section');host.id='path3d';host.className='path3d';host.hidden=true;
    host.setAttribute('role','dialog');host.setAttribute('aria-modal','true');host.setAttribute('aria-labelledby','p3cs');
    const modeBtn=(id,icon,label,key,flight)=>`<button type="button" class="p3-mode" id="p3${id}" title="${label} · ${key}" aria-pressed="false"${flight?' data-flight':''}>${ICON[icon]}<span>${label}</span></button>`;
    const tool=(id,icon,tip,key,flight)=>`<button type="button" class="p3-btn" id="p3${id}" data-tip="${tip}${key?' · '+key:''}" aria-label="${tip}" aria-pressed="false"${flight?' data-flight':''}>${ICON[icon]}</button>`;
    host.innerHTML=`<canvas class="p3-gl" id="path3dCanvas" tabindex="0" role="img" aria-label="Interactive 3D flight view. Drag to orbit, right-drag or Shift-drag to pan, scroll or pinch to zoom, arrow keys to rotate, Escape returns to the map."></canvas>
      <div class="p3-vig"></div>
      <canvas class="p3-inst" id="p3inst" aria-hidden="true"></canvas>
      <div class="p3-labels" id="p3labels"></div>
      <div class="p3-hud p3-glass">
        <div class="p3-world">
          <div class="p3-row"><button type="button" class="p3-back" data-close title="Back to the 2D map (Esc)">${ICON.back}Map</button><h3>Live Globe</h3></div>
          <p id="p3wstats">Every virtual flight, live.</p>
          <div class="p3-wsearch">${ICON.search}<input id="p3wq" type="search" placeholder="Find A Callsign Or Airport…" autocomplete="off" aria-label="Find a flight"></div>
          <div class="p3-wres" id="p3wres"></div>
          <p>Click any aircraft to follow it in 3D.</p>
        </div>
        <div class="p3-flight" style="display:grid;gap:12px">
        <div class="p3-row"><button type="button" class="p3-back" id="path3dClose" data-close title="Back to the 2D map (Esc)">${ICON.back}Map</button><strong class="p3-cs" id="p3cs">-</strong><button type="button" class="p3-star" id="p3star" aria-pressed="false" title="Add to watchlist - get alerts when it departs, lands or goes offline">★</button><div class="p3-chips" id="p3chips"></div></div>
        <div class="p3-sub" id="p3who" style="margin-top:-6px"></div>
        <div><div class="p3-route"><div class="p3-ap"><small>From</small><span id="p3dep">-</span></div><div class="p3-track"><div class="p3-fill" id="p3fill" style="width:0"></div><div class="p3-plane" id="p3plane" style="left:0">${ICON.plane}</div></div><div class="p3-ap r"><small>To</small><span id="p3arr">-</span></div></div></div>
        <div class="p3-sub" id="p3sub"><span>-</span><span></span></div>
        <div class="p3-metrics">
          <div class="p3-m"><small>Altitude</small><b id="p3alt">-</b><i id="p3vs">-</i></div>
          <div class="p3-m"><small>Speed</small><b id="p3gs">-</b><i id="p3mach">ground</i></div>
          <div class="p3-m"><small>Heading</small><b id="p3hdg">-</b><i id="p3card">-</i></div>
          <div class="p3-m"><small>Squawk</small><b id="p3sq">-</b><i id="p3type">-</i></div>
        </div>
        <div class="p3-status" id="p3status" role="status"><span class="p3-dot"></span><span id="p3statusTxt">Connecting…</span></div>
        </div>
      </div>
      <div class="p3-tools p3-glass" role="toolbar" aria-label="3D view controls">
        ${tool('Orbit','orbit','Auto-Orbit','Space')}${tool('Curtain','curtain','Altitude Curtain','',1)}${tool('Traffic','traffic','Other Traffic','')}${tool('Labels','labels','Label Style','L')}<hr>
        ${tool('Settings','gear','3D Settings','S')}${tool('Snap','camera','Save Snapshot','P')}${tool('Full','full','Full Screen','')}${tool('Help','help','Controls & Shortcuts','?')}
      </div>
      <div class="p3-modes p3-glass" role="toolbar" aria-label="Camera">
        ${modeBtn('Follow','follow','Outside','F',1)}${modeBtn('Chase','chase','Chase','C',1)}${modeBtn('Cockpit','cockpit','Cockpit','V',1)}${modeBtn('Overview','overview','Whole Flight','O',1)}${modeBtn('Top','top','Top-Down','T')}
      </div>
      <div class="p3-set p3-glass" id="p3set" hidden role="dialog" aria-label="3D settings">
        <div><h5>Aircraft Labels</h5><div class="p3-seg" data-set="labels"><button data-v="off">Off</button><button data-v="cs">Callsign</button><button data-v="csalt">+ Altitude</button><button data-v="full">Full</button></div></div>
        <div class="p3-rng"><span>Label Background</span><input type="range" min="0" max="100" data-set="lblA"></div>
        <div><h5>Show</h5>
          <label class="p3-tg">3D Models For Nearby Traffic<input type="checkbox" data-set="models"></label>
          <label class="p3-tg">Trails For Nearby Traffic<input type="checkbox" data-set="trails"></label>
          <label class="p3-tg">Active Airports<input type="checkbox" data-set="airports"></label>
          <label class="p3-tg">Aircraft Shadows<input type="checkbox" data-set="shadows"></label>
          <label class="p3-tg">Moving Map<input type="checkbox" data-set="minimap"></label>
          <label class="p3-tg">City Names<input type="checkbox" data-set="cities"></label>
        </div>
        <div><h5>Lighting</h5><div class="p3-seg" data-set="light"><button data-v="live">Real Time</button><button data-v="day">Always Day</button><button data-v="night">Night</button></div></div>
        <div><h5>Image Quality</h5><div class="p3-seg" data-set="quality"><button data-v="low">Fast</button><button data-v="balanced">Balanced</button><button data-v="high">Sharp</button></div></div>
      </div>
      <div class="p3-scale p3-glass"><span>Height</span><input id="p3scale" type="range" min="0" max="100" value="40" aria-label="Altitude exaggeration"><output id="p3scaleOut">×6</output><button type="button" id="p3auto" aria-pressed="true" title="Scale height with zoom">Auto</button></div>
      <div class="p3-mini p3-glass" id="p3mini"><canvas id="p3miniC" aria-label="Moving map"></canvas><button type="button" id="p3miniOut" style="left:50px" aria-label="Zoom out moving map">−</button><button type="button" id="p3miniIn" style="right:50px" aria-label="Zoom in moving map">+</button></div>
      <div class="p3-prof p3-glass" id="p3prof">
        <div class="p3-prof-head"><div class="p3-seg sm" id="p3pmode"><button data-v="alt" aria-pressed="true">Altitude</button><button data-v="spd">Speed</button></div><span class="p3-key"><i class="rec"></i>Live Trail</span><span class="p3-key opt"><i class="est"></i>Estimated</span><span class="p3-key"><i class="pln"></i>Planned</span><span class="sp"></span>
          <span class="p3-rp"><button type="button" class="pl" id="p3play" aria-label="Replay the recorded trail" title="Replay The Recorded Trail">${ICON.play}</button><button type="button" class="sp" id="p3rspd" title="Replay speed">×30</button><span id="p3rinfo"></span></span>
          <span id="p3profInfo"></span><button type="button" class="p3-min" id="p3min" aria-label="Collapse profile">${ICON.down}</button></div>
        <canvas id="p3profCanvas" aria-label="Altitude profile along the route"></canvas>
      </div>
      <div class="p3-card p3-glass" id="p3info" hidden></div>
      <div class="p3-tip p3-glass" id="path3dTip" hidden></div>
      <div class="p3-hint p3-glass" id="p3hint"><b>Drag</b> to orbit · <b>Right-drag</b> to pan · <b>Scroll</b> to zoom · <b>?</b> for shortcuts</div>
      <div class="p3-toast p3-glass" id="p3toast"></div>
      <div class="p3-helpsheet p3-glass" id="p3help" hidden><h4>3D Controls</h4><table>
        <tr><td><kbd>Drag</kbd></td><td>Orbit the camera (look around in the cockpit)</td></tr>
        <tr><td><kbd>Right-drag</kbd> <kbd>Shift</kbd>+drag</td><td>Pan across the map</td></tr>
        <tr><td><kbd>Scroll</kbd> <kbd>Pinch</kbd> <kbd>+</kbd><kbd>−</kbd></td><td>Zoom</td></tr>
        <tr><td><kbd>F</kbd> <kbd>C</kbd> <kbd>V</kbd></td><td>Outside, chase and cockpit views</td></tr>
        <tr><td><kbd>O</kbd> <kbd>T</kbd></td><td>Whole flight, top-down</td></tr>
        <tr><td><kbd>Space</kbd></td><td>Auto-orbit on/off</td></tr>
        <tr><td><kbd>L</kbd></td><td>Cycle label style (off, callsign, + altitude, full)</td></tr>
        <tr><td><kbd>R</kbd></td><td>Replay the recorded trail</td></tr>
        <tr><td><kbd>S</kbd> <kbd>P</kbd></td><td>Settings, save a snapshot</td></tr>
        <tr><td><kbd>Esc</kbd></td><td>Back to the 2D map</td></tr>
        <tr><td>Click a plane</td><td>Flight details, then “Go to aircraft”</td></tr>
        <tr><td>Profile chart</td><td>Hover to read altitude/speed, click to fly the camera there</td></tr>
      </table><button type="button" class="p3-go" id="p3helpX">Got It</button></div>
      <div class="p3-fade" id="p3fade"></div>`;
    document.getElementById('content').appendChild(host);
    const $=id=>host.querySelector('#'+id);
    const canvas=$('path3dCanvas'),labelsEl=$('p3labels'),profCanvas=$('p3profCanvas'),tipEl=$('path3dTip'),cardEl=$('p3info'),miniC=$('p3miniC');

    // === settings (per-viewer convenience) ===
    const DEF={labels:'csalt',lblA:.72,models:true,trails:true,airports:true,shadows:true,minimap:true,cities:true,light:'live',quality:'balanced'};
    let S=Object.assign({},DEF);try{Object.assign(S,JSON.parse(localStorage.getItem('pss_p3_settings')||'{}'));}catch(e){}
    const saveS=()=>{try{localStorage.setItem('pss_p3_settings',JSON.stringify(S));}catch(e){}};
    const LABEL_MODES=['off','cs','csalt','full'],LABEL_NAMES={off:'Labels Off',cs:'Callsign Labels',csalt:'Callsign + Altitude',full:'Full Labels'};

    // === state ===
    let gl=null,P={},buf={},glOk=false,active=false,visible=true,raf=0,lastT=0,width=1,height=1,ratio=1;
    let snap=null,route=[],routeKey='',routeToken=0,routePending=false,dense=null,plan=null,profile=null,world=false,worldLocked=false;
    let recorded=[],traffic=[],trafficT=0,near=[],airports=[],hoverS=null,hoverTraffic=null,dirtyGeom=true,priorFocus=null,inertNodes=[];
    let mode='follow',orbitOn=false,curtainOn=true,trafficOn=true,autoScale=true,manualBoost=6,profMode='alt';
    let texReady=false,local={on:false,busy:false,lonC:0,latC:0,rect:[0,0,1,1],span:0,center:null};
    const cam={lat:0,lon:0,alt:0,dist:400,yaw:0,pitch:38*RAD};
    const goal={lat:0,lon:0,alt:0,dist:400,yaw:0,pitch:38*RAD};
    const ck={yaw:0,pitch:-4*RAD}; // cockpit look offsets
    let flying=0,interacting=false;
    const replay={on:false,playing:false,t:0,speed:30};
    let recSize=null,recDrive=false,recSaved=null,recAc=null,recPlan=[]; // a recording fixes the drawing size and shape, steps the frames on the video's clock, and puts the viewer's settings back; recAc and recPlan say where the aircraft and its planned path were drawn
    let miniRange=260,cardFor=null;
    const pointers=new Map();let pinch=0,panMode=false;
    let view=null;
    const theme=()=>document.documentElement.dataset.theme==='day'?'day':'night';
    const boost=()=>mode==='cockpit'?1:autoScale?clamp(Math.round(cam.dist*.22/10.7*10)/10,1.5,world?25:60):manualBoost;

    // === WebGL setup ===
    function initGL(){
      gl=canvas.getContext('webgl2',{antialias:true,alpha:false,premultipliedAlpha:false,powerPreference:'high-performance'});
      if(!gl){showMsg('Your browser does not support WebGL 2, which the 3D view needs. The 2D map is still available.');return false;}
      try{P.globe=compile(gl,GLOBE_VS,GLOBE_FS);P.line=compile(gl,LINE_VS,LINE_FS);P.curt=compile(gl,CURT_VS,CURT_FS);P.pt=compile(gl,PT_VS,PT_FS);P.mesh=compile(gl,MESH_VS,MESH_FS);}
      catch(e){console.error('[3D]',e);showMsg('The 3D view could not start on this device. The 2D map is still available.');return false;}
      buf.quad=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,buf.quad);gl.bufferData(gl.ARRAY_BUFFER,new Float32Array([-1,-1,1,-1,-1,1,1,1]),gl.STATIC_DRAW);
      const pm=planeMesh();buf.plane={v:gl.createBuffer(),n:gl.createBuffer(),count:pm.count};
      gl.bindBuffer(gl.ARRAY_BUFFER,buf.plane.v);gl.bufferData(gl.ARRAY_BUFFER,pm.p,gl.STATIC_DRAW);gl.bindBuffer(gl.ARRAY_BUFFER,buf.plane.n);gl.bufferData(gl.ARRAY_BUFFER,pm.n,gl.STATIC_DRAW);
      TEX.gl=gl;TEX.global=null;TEX.lights=null;TEX.local=gl.createTexture();TEX.theme=null;
      gl.bindTexture(gl.TEXTURE_2D,TEX.local);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,1,1,0,gl.RGBA,gl.UNSIGNED_BYTE,new Uint8Array([0,0,0,255]));
      dirtyGeom=true;glOk=true;return true;
    }
    function showMsg(t){let m=host.querySelector('.p3-msg');if(!m){m=document.createElement('div');m.className='p3-msg';host.appendChild(m);}m.textContent=t;}
    canvas.addEventListener('webglcontextlost',e=>{e.preventDefault();glOk=false;texReady=false;stop();});
    canvas.addEventListener('webglcontextrestored',()=>{P={};buf={};if(initGL()){ensureTextures();start();}});
    function mkTex(src,mips){const t=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,t);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,gl.RGBA,gl.UNSIGNED_BYTE,src);
      gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.REPEAT);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE);
      gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.LINEAR);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,mips?gl.LINEAR_MIPMAP_LINEAR:gl.LINEAR);
      if(mips)gl.generateMipmap(gl.TEXTURE_2D);const an=gl.getExtension('EXT_texture_filter_anisotropic');if(an&&mips)gl.texParameterf(gl.TEXTURE_2D,an.TEXTURE_MAX_ANISOTROPY_EXT,8);return t;}
    const small=()=>Math.min(screen.width,screen.height)<700||matchMedia('(pointer:coarse)').matches;
    function ensureTextures(){
      if(!glOk)return;const th=theme();if(TEX.theme===th&&TEX.global)return;
      prepGeo(options.geo);
      const max=gl.getParameter(gl.MAX_TEXTURE_SIZE),W=Math.min(max,small()||S.quality==='low'?2048:4096),H=W/2;
      const c=document.createElement('canvas');c.width=W;c.height=H;paint(c.getContext('2d'),W,H,{lon0:-180,lat0:-90,lon1:180,lat1:90,lonC:0},PAL[th],false);
      if(TEX.global)gl.deleteTexture(TEX.global);TEX.global=mkTex(c,true);c.width=c.height=1;
      if(!TEX.lights){const l=document.createElement('canvas');l.width=2048;l.height=1024;paintLights(l.getContext('2d'),2048,1024);TEX.lights=mkTex(l,true);l.width=l.height=1;}
      TEX.theme=th;texReady=true;local.span=0;local.on=false;
    }
    function updateLocal(){
      if(local.busy||!texReady)return;
      const vis=visibleSpan();if(vis>2600){local.on=false;return;}
      const c=unit(cam.lat,cam.lon),want=clamp(vis*2.4,40,5000),moved=local.center?arc(c,local.center)*R:1e9;
      if(local.on&&moved<local.span*.18&&want<local.span*1.35&&want>local.span*.45)return;
      local.busy=true;const th=theme();
      setTimeout(()=>{
        if(!active||!glOk){local.busy=false;return;}
        const S0=small()||S.quality==='low'?2048:S.quality==='high'?4096:3072,latSpan=want/111.2,latC=clamp(cam.lat,-84+latSpan/2,84-latSpan/2);
        const lonSpan=Math.min(170,latSpan/Math.max(.08,Math.cos(latC*RAD)));
        const H=S0,W=Math.round(clamp(S0*lonSpan/latSpan*Math.cos(latC*RAD),512,S0));
        const cv=document.createElement('canvas');cv.width=W;cv.height=H;
        paint(cv.getContext('2d'),W,H,{lon0:cam.lon-lonSpan/2,lon1:cam.lon+lonSpan/2,lat0:latC-latSpan/2,lat1:latC+latSpan/2,lonC:cam.lon},PAL[th],true);
        gl.bindTexture(gl.TEXTURE_2D,TEX.local);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,gl.RGBA,gl.UNSIGNED_BYTE,cv);
        gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE);
        gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.LINEAR);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR_MIPMAP_LINEAR);gl.generateMipmap(gl.TEXTURE_2D);
        cv.width=cv.height=1;
        local={on:true,busy:false,lonC:cam.lon,latC,rect:[-lonSpan/2,latC+latSpan/2,lonSpan,latSpan],span:want,center:unit(latC,cam.lon)};
      },0);
    }

    // === buffers ===
    function lineBatch(lines){
      let nv=0,ni=0;for(const l of lines)if(l.length>1){nv+=l.length*2;ni+=(l.length-1)*6;}
      const V=new Float32Array(nv*19),I=new Uint32Array(ni);let v=0,i=0,base=0;
      for(const l of lines){if(l.length<2)continue;const n=l.length;
        for(let k=0;k<n;k++){const c=l[k],p=l[Math.max(0,k-1)],q=l[Math.min(n-1,k+1)];
          for(const s of [-1,1]){V.set([c.u[0],c.u[1],c.u[2],c.a,p.u[0],p.u[1],p.u[2],p.a,q.u[0],q.u[1],q.u[2],q.a,s,c.d||0,c.c[0],c.c[1],c.c[2],c.c[3]==null?1:c.c[3]],v);v+=19;}}
        for(let k=0;k<n-1;k++){const a=base+k*2;I.set([a,a+1,a+2,a+1,a+3,a+2],i);i+=6;}base+=n*2;}
      return upload('line',V,I);
    }
    function upload(kind,V,I){const b={kind,v:gl.createBuffer(),i:I?gl.createBuffer():null,count:I?I.length:V.length};
      gl.bindBuffer(gl.ARRAY_BUFFER,b.v);gl.bufferData(gl.ARRAY_BUFFER,V,gl.DYNAMIC_DRAW);if(I){gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,b.i);gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,I,gl.DYNAMIC_DRAW);}return b;}
    function freeB(b){if(!b||!gl)return;gl.deleteBuffer(b.v);if(b.i)gl.deleteBuffer(b.i);}
    function setAttr(prog,name,size,stride,off){const loc=prog.a[name];if(loc==null||loc<0)return;gl.enableVertexAttribArray(loc);gl.vertexAttribPointer(loc,size,gl.FLOAT,false,stride*4,off*4);}
    function disableAll(p){for(const k in p.a)if(p.a[k]>=0)gl.disableVertexAttribArray(p.a[k]);}
    function drawLines(b,o){if(!b||!b.count)return;const p=P.line;gl.useProgram(p.p);
      gl.bindBuffer(gl.ARRAY_BUFFER,b.v);gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,b.i);
      setAttr(p,'aC',4,19,0);setAttr(p,'aP',4,19,4);setAttr(p,'aN',4,19,8);setAttr(p,'aS',1,19,12);setAttr(p,'aD',1,19,13);setAttr(p,'aCol',4,19,14);
      gl.uniformMatrix4fv(p.u.uVP,false,view.vp32);gl.uniform2f(p.u.uRes,width/2,height/2);gl.uniform1f(p.u.uW,o.w);gl.uniform1f(p.u.uAS,o.ground?0:view.as);
      gl.uniform1f(p.u.uLift,o.lift!=null?o.lift:view.lift);gl.uniform1f(p.u.uA,o.a==null?1:o.a);gl.uniform1f(p.u.uMode,o.glow?1:0);gl.uniform1f(p.u.uDash,o.dash||0);gl.uniform1f(p.u.uDashOff,o.off||0);
      gl.drawElements(gl.TRIANGLES,b.count,gl.UNSIGNED_INT,0);disableAll(p);}
    function pointBatch(pts){const V=new Float32Array(pts.length*9);pts.forEach((q,k)=>V.set([q.u[0],q.u[1],q.u[2],q.a,q.c[0],q.c[1],q.c[2],q.c[3]==null?1:q.c[3],q.s||1],k*9));return upload('pt',V,null);}
    function drawPoints(b,o){if(!b||!b.count)return;const p=P.pt;gl.useProgram(p.p);gl.bindBuffer(gl.ARRAY_BUFFER,b.v);
      setAttr(p,'aU',4,9,0);setAttr(p,'aCol',4,9,4);setAttr(p,'aSz',1,9,8);
      gl.uniformMatrix4fv(p.u.uVP,false,view.vp32);gl.uniform1f(p.u.uAS,o.ground?0:view.as);gl.uniform1f(p.u.uPx,ratio);gl.uniform1f(p.u.uLift,view.lift);
      gl.uniform1f(p.u.uMin,o.min||.6);gl.uniform1f(p.u.uMax,o.max||1.6);gl.uniform3f(p.u.uEye,...view.eye);gl.uniform1f(p.u.uMode,o.mode||0);
      gl.drawArrays(gl.POINTS,0,b.count/9);disableAll(p);}
    function drawMesh(Mm,col,rim,shadowA){const p=P.mesh;gl.useProgram(p.p);gl.bindBuffer(gl.ARRAY_BUFFER,buf.plane.v);setAttr(p,'aP',3,3,0);gl.bindBuffer(gl.ARRAY_BUFFER,buf.plane.n);setAttr(p,'aNrm',3,3,0);
      gl.uniformMatrix4fv(p.u.uVP,false,view.vp32);gl.uniformMatrix4fv(p.u.uM,false,Mm);gl.uniform3f(p.u.uCol,...col);gl.uniform3f(p.u.uRimCol,...rim);gl.uniform1f(p.u.uShadow,shadowA||0);
      gl.uniform3fv(p.u.uLight,norm(sub(view.eye,[Mm[12],Mm[13],Mm[14]])));gl.drawArrays(gl.TRIANGLES,0,buf.plane.count);disableAll(p);}

    // === flight data → geometry ===
    function parseCruise(s){if(s==null)return 0;s=String(s).toUpperCase().trim();let m=s.match(/^(?:FL|F)\s*(\d{2,3})$/);if(m)return +m[1]*100;
      m=s.match(/^[AS]?(\d{3,5})$/);if(m){const v=+m[1];return v<1000?v*100:v;}m=s.match(/(\d{3,5})/);if(m){const v=+m[1];return v<1000?v*100:v;}return 0;}
    function buildDense(){
      dense=null;if(route.length<2)return;
      const pts=[];let s=0;const total0=route.reduce((t,p,i)=>i?t+arc(unit(...route[i-1].coords),unit(...p.coords))*R:0,0);
      const step=clamp(total0/700,2,60);
      for(let i=0;i<route.length;i++){const u=unit(...route[i].coords);
        if(i===0){pts.push({u,s:0,wp:0});continue;}
        const a=unit(...route[i-1].coords),w=arc(a,u)*R,n=Math.max(1,Math.ceil(w/step));
        for(let k=1;k<=n;k++){pts.push({u:slerp(a,u,k/n),s:s+w*k/n,wp:k===n?i:-1});}s+=w;}
      dense=s>3?{pts,total:s}:null;
    }
    function alongTrack(u,hint){
      if(!dense)return null;const pts=dense.pts;let best=1e9,bi=0;
      const lo=hint!=null?Math.max(0,hint-60):0,hi=hint!=null?Math.min(pts.length-1,hint+160):pts.length-1;
      for(let i=lo;i<=hi;i++){const d=arc(u,pts[i].u);if(d<best){best=d;bi=i;}}
      let s=pts[bi].s,bs=null,bx=1e9;
      for(const [a,b] of [[bi-1,bi],[bi,bi+1]]){if(a<0||b>=pts.length)continue;const A=pts[a].u,B=pts[b].u,L=arc(A,B)*R;if(L<1e-6)continue;
        const nrm=norm(cross(A,B)),xt=Math.asin(clamp(dot(u,nrm),-1,1))*R,at=Math.atan2(dot(u,norm(cross(nrm,A))),dot(u,A))*R;
        if(at>=-1&&at<=L+1&&Math.abs(xt)<bx){bx=Math.abs(xt);bs=pts[a].s+clamp(at,0,L);}}
      if(bs!=null)s=bs;return {s,i:bi,x:bs!=null?bx:best*R};
    }
    function pointAtS(s){const pts=dense.pts;let lo=0,hi=pts.length-1;while(hi-lo>1){const m=(lo+hi)>>1;if(pts[m].s<s)lo=m;else hi=m;}
      const a=pts[lo],b=pts[hi],f=b.s>a.s?clamp((s-a.s)/(b.s-a.s),0,1):0;return slerp(a.u,b.u,f);}
    function buildPlan(){
      plan=null;if(!dense||!snap)return;
      const fp=snap.p.flight_plan||{},total=dense.total,cur=Number.isFinite(snap.p.altitude)?snap.p.altitude:0;
      const recMax=recorded.reduce((m,p)=>Math.max(m,p.alt),0);
      let cruise=parseCruise(fp.altitude)||Math.max(recMax,cur)||30000;cruise=clamp(cruise,1500,60000);
      const jet=cruise>=18000,climbNm=jet?3.4:2.2,descNm=jet?3.1:2.6;
      let toc=cruise/1000*climbNm*NM,tod=cruise/1000*descNm*NM,peak=cruise;
      if(toc+tod>total*.94){const f=total*.94/(toc+tod);toc*=f;tod*=f;peak=cruise*f;}
      const planAlt=s=>s<toc?peak*(1-Math.pow(1-s/toc,1.7)):s>total-tod?peak*Math.pow(clamp((total-s)/tod,0,1),1.08):peak;
      plan={total,cruise,peak,toc,tod:total-tod,planAlt,climbNm,descNm,tas:+fp.cruise_tas||0};
    }
    const move=(u,hdg,km)=>{if(km<=0)return u;const f=frame(u),dir=add(mul(f.north,Math.cos(hdg)),mul(f.east,Math.sin(hdg)));return norm(add(u,mul(dir,km/R)));};
    function liveState(){
      const p=snap.p,alt=Number.isFinite(p.altitude)?p.altitude:0,hdg=(+p.heading||0)*RAD,gs=+p.groundspeed||0;
      const dt=clamp((Date.now()-(snap.lastSeen||Date.now()))/1000,0,90)*(snap.missing?0:1);
      return {u:move(unit(p.latitude,p.longitude),hdg,gs*NM*dt/3600),alt,hdg,gs};
    }
    function currentState(){
      if(!replay.on||recorded.length<2)return liveState();
      const t=replay.t;let k=1;while(k<recorded.length-1&&recorded[k].t<t)k++;
      const a=recorded[k-1],b=recorded[k],f=clamp((t-a.t)/Math.max(1,b.t-a.t),0,1),u=slerp(a.u,b.u,f);
      const fa=frame(a.u),dv=sub(b.u,a.u),hdg=len(dv)>1e-9?Math.atan2(dot(dv,fa.east),dot(dv,fa.north)):(+snap.p.heading||0)*RAD;
      const gs=b.gs||(arc(a.u,b.u)*R/NM)/Math.max(1e-6,(b.t-a.t)/3600000);
      return {u,alt:lerp(a.alt,b.alt,f),hdg,gs};
    }
    function rebuildFlight(){
      for(const k of ['trail','shadow','est','plan','planCk','stems','curtain','beams','wps','apts'])freeB(buf[k]),buf[k]=null;
      profile=null;recorded=[];recPlan=[];if(!snap)return;
      const day=theme()==='day';
      recorded=snap.points.map(p=>({u:unit(p[0],p[1]),alt:p[2],t:p[3],gap:p[4],gs:p[5]||0}));
      buildPlan();
      const segs=[];let cur=[],hint=null;
      recorded.forEach(p=>{if(p.gap&&cur.length){segs.push(cur);cur=[];}
        const c=altRGB(p.alt);let d=0;if(dense){const at=alongTrack(p.u,hint);if(at){hint=at.i;d=at.s;p.s=at.s;}}
        cur.push({u:p.u,a:p.alt,c:[c[0],c[1],c[2],1],d});});
      if(cur.length)segs.push(cur);
      buf.trail=lineBatch(segs);
      buf.shadow=lineBatch(segs.map(s=>s.map(q=>({u:q.u,a:0,c:day?[.2,.3,.4,.35]:[0,0,0,.55],d:q.d}))));
      {const tris=[];let dAcc=0;
        for(const s of segs){for(let k=1;k<s.length;k++){const a=s[k-1],b=s[k],w=arc(a.u,b.u)*R;dAcc+=w;
          const ca=altRGB(a.a),cb=altRGB(b.a),A=[a.u[0],a.u[1],a.u[2],a.a],B=[b.u[0],b.u[1],b.u[2],b.a];
          const v=(U,t,c,d)=>tris.push(U[0],U[1],U[2],U[3],t,d,c[0],c[1],c[2]);
          v(A,0,ca,dAcc-w);v(B,0,cb,dAcc);v(B,1,cb,dAcc);v(A,0,ca,dAcc-w);v(B,1,cb,dAcc);v(A,1,ca,dAcc-w);}}
        buf.curtain=upload('curt',new Float32Array(tris),null);}
      profile={est:[],rec:recorded.filter(p=>p.s!=null).map(p=>[p.s,Math.max(0,p.alt),p.t,p.gs]),plan:[],ac:null,wps:[]};
      if(dense&&plan){
        const st=liveState(),acAt=alongTrack(st.u),sAc=acAt?acAt.s:0;profile.ac=[sAc,st.alt];
        const first=recorded.find(p=>p.s!=null),s0=first?first.s:sAc,a0=first?first.alt:st.alt,estPts=[],planPts=[];
        if(s0>1){const n=Math.max(8,Math.ceil(s0/(dense.total/500)));
          for(let k=0;k<=n;k++){const s=s0*k/n,base=plan.planAlt(s),w=smooth(s/s0),alt=Math.max(0,base+(a0-plan.planAlt(s0))*w*w);
            estPts.push({u:k===n&&first?first.u:pointAtS(s),a:alt,c:day?[.18,.28,.4,.95]:[.8,.87,.95,.85],d:s});profile.est.push([s,alt]);}}
        const tot=dense.total,pc=day?[.03,.55,.7]:[.55,.93,1];
        if(sAc<tot-1){
          const climbTgt=s=>st.alt>=plan.peak-300?st.alt:Math.min(plan.peak,st.alt+(s-sAc)/(plan.climbNm*NM)*1000);
          const capK=1000/(plan.descNm*NM),steep=st.alt>(tot-sAc)*capK&&st.alt>0;
          const cap=s=>steep?st.alt*(tot-s)/Math.max(1,tot-sAc):(tot-s)*capK,altAt=s=>Math.max(0,Math.min(climbTgt(s),cap(s)));
          planPts.push({u:st.u,a:st.alt,c:[pc[0],pc[1],pc[2],.95],d:sAc});profile.plan.push([sAc,st.alt]);
          for(const q of dense.pts){if(q.s<=sAc+.5)continue;const a=altAt(q.s);planPts.push({u:q.u,a,c:[pc[0],pc[1],pc[2],.95],d:q.s});profile.plan.push([q.s,a]);}
          const stems=[],wpts=[];
          for(const q of dense.pts){if(q.wp<=0||q.wp>=route.length-1)continue;const a=q.s>sAc?altAt(q.s):(q.s<s0?Math.max(0,plan.planAlt(q.s)):null);if(a==null)continue;
            stems.push([{u:q.u,a:0,c:[pc[0],pc[1],pc[2],0],d:0},{u:q.u,a,c:[pc[0],pc[1],pc[2],.35],d:0}]);wpts.push({u:q.u,a,c:[pc[0],pc[1],pc[2],.95],s:7});
            profile.wps.push({s:q.s,a,ident:route[q.wp].ident,info:route[q.wp].info,u:q.u});}
          buf.stems=lineBatch(stems);buf.wps=pointBatch(wpts);
        }
        buf.est=lineBatch([estPts]);buf.plan=lineBatch([planPts]);recPlan=[estPts,planPts];buf.planCk=lineBatch([planPts.slice(1)]);
        const beams=[],apts=[];
        [[route[0],[.2,.83,.6]],[route[route.length-1],[.96,.45,.71]]].forEach(([r,c])=>{const u=unit(...r.coords);
          beams.push([{u,a:0,c:[c[0],c[1],c[2],.9],d:0},{u,a:42000,c:[c[0],c[1],c[2],0],d:0}]);apts.push({u,a:0,c:[c[0],c[1],c[2],1],s:14});});
        buf.beams=lineBatch(beams);buf.apts=pointBatch(apts);
      }
    }
    function rebuildTraffic(){
      traffic=[];trafficT=Date.now();const me=snap&&!world?snap.key:null;
      for(const p of (options.traffic&&options.traffic())||[]){if(!p||!Number.isFinite(p.latitude)||!Number.isFinite(p.longitude))continue;
        const k=(p._network||'VATSIM')+':'+p.callsign;if(k===me)continue;const alt=Number.isFinite(p.altitude)?Math.max(0,p.altitude):0;
        traffic.push({p,k,u0:unit(p.latitude,p.longitude),u:unit(p.latitude,p.longitude),alt,hdg:(+p.heading||0)*RAD,gs:+p.groundspeed||0,c:altRGB(alt)});}
      airports=S.airports&&options.airports?(options.airports()||[]).map(a=>({...a,u:unit(a.lat,a.lon)})).sort((a,b)=>b.score-a.score):[];
      apsN=-1;
      refreshTraffic(true);
    }
    // Dead-reckon traffic once a second; nearest aircraft get models, trails and labels.
    let trafficTick=0,trailTick=0,apsN=-1;
    function refreshTraffic(force){
      const now=performance.now();if(!force&&now-trafficTick<1000)return;trafficTick=now;
      const dt=clamp((Date.now()-trafficT)/1000,0,90);
      for(const t of traffic)t.u=t.gs>30?move(t.u0,t.hdg,t.gs*NM*dt/3600):t.u0;
      // Airport pins thin out as you zoom out, so the globe never turns into a carpet of dots.
      const vsA=visibleSpan(),nA=Math.min(airports.length,vsA>6000?40:vsA>2500?90:vsA>900?180:400);
      if(nA!==apsN){apsN=nA;freeB(buf.aps);buf.aps=pointBatch(airports.slice(0,nA).map(a=>({u:a.u,a:0,c:[.96,.62,.04,.9],s:a.score>20?9:a.score>6?7.5:6})));}
      freeB(buf.traffic);buf.traffic=pointBatch(traffic.map(t=>({u:t.u,a:t.alt,c:[t.c[0],t.c[1],t.c[2],.95],s:t.alt<500?3.2:4.2})));
      const c=unit(cam.lat,cam.lon),lim=Math.max(60,visibleSpan()*.9)/R,list=[];
      for(const t of traffic){const d=arc(c,t.u);if(d<lim)list.push([d,t]);}
      list.sort((a,b)=>a[0]-b[0]);near=list.slice(0,world?40:80).map(x=>x[1]);
      freeB(buf.stalks);buf.stalks=lineBatch(near.slice(0,160).filter(t=>t.alt>300).map(t=>[{u:t.u,a:0,c:[t.c[0],t.c[1],t.c[2],0],d:0},{u:t.u,a:t.alt,c:[t.c[0],t.c[1],t.c[2],.45],d:0}]));
      if(force||now-trailTick>5000){trailTick=now;freeB(buf.ttrails);buf.ttrails=null;
        if(S.trails&&options.trail){const lines=[];for(const t of near.slice(0,40)){const pts=options.trail(t.p)||[];if(pts.length<2)continue;let seg=[];
          for(const q of pts){if(q[4]&&seg.length){lines.push(seg);seg=[];}const cc=altRGB(q[2]);seg.push({u:unit(q[0],q[1]),a:q[2],c:[cc[0],cc[1],cc[2],.75],d:0});}
          seg.push({u:t.u,a:t.alt,c:[t.c[0],t.c[1],t.c[2],.75],d:0});lines.push(seg);}
          buf.ttrails=lineBatch(lines);}}
    }
    function rebuild(){if(!glOk)return;dirtyGeom=false;rebuildFlight();rebuildTraffic();drawProfile();}

    // === camera ===
    function visibleSpan(){return mode==='cockpit'?600:cam.dist*Math.tan(FOV/2)*2*1.4;}
    function acWorld(st,as){return mul(st.u,R+st.alt*as);}
    let shiftCache=null,shiftT=0;
    function lensShift(){const now=performance.now();if(shiftCache&&now-shiftT<500)return shiftCache;shiftT=now;
      if(mode==='cockpit'||world)return shiftCache=[0,0];
      const hb=host.getBoundingClientRect(),H=hb.height||1;let top=0,bot=0;
      const hud=host.querySelector('.p3-hud').getBoundingClientRect(),prof=$('p3prof').getBoundingClientRect(),tools=host.querySelector('.p3-tools').getBoundingClientRect();
      if(hb.width<761){top=hud.bottom-hb.top;bot=hb.bottom-Math.min(tools.top,prof.top);}else{bot=hb.bottom-prof.top;}
      const c=(top+(H-bot))/2;return shiftCache=[0,clamp(1-2*c/H,-.5,.5)];}
    function computeView(){
      const as=FT*boost();let eye,tgt,upv;
      if(mode==='cockpit'&&snap){
        const st=currentState(),f=frame(st.u),hd=st.hdg+ck.yaw,h=add(mul(f.north,Math.cos(hd)),mul(f.east,Math.sin(hd)));
        const look=norm(add(mul(h,Math.cos(ck.pitch)),mul(f.up,Math.sin(ck.pitch))));
        eye=add(acWorld(st,as),add(mul(f.up,.004),mul(add(mul(f.north,Math.cos(st.hdg)),mul(f.east,Math.sin(st.hdg))),.02)));
        tgt=add(eye,look);upv=norm(sub(f.up,mul(look,dot(f.up,look))));
      }else{
        tgt=mul(unit(cam.lat,cam.lon),R+cam.alt);const f=frame(norm(tgt)),h=add(mul(f.north,Math.cos(cam.yaw)),mul(f.east,Math.sin(cam.yaw)));
        eye=add(tgt,add(mul(h,-cam.dist*Math.cos(cam.pitch)),mul(f.up,cam.dist*Math.sin(cam.pitch))));
        if(len(eye)<R+.35)eye=mul(norm(eye),R+.35);upv=add(mul(f.up,Math.cos(cam.pitch)),mul(h,Math.sin(cam.pitch)));
      }
      const L=M.look(eye,tgt,upv),er=len(eye),eyeAlt=er-R,maxElev=as*50000+20,dist=len(sub(tgt,eye));
      const near=mode==='cockpit'?.003:clamp(Math.min(eyeAlt*.35,dist*.25),.004,500);
      const far=Math.sqrt(Math.max(0,er*er-R*R))+Math.sqrt((R+maxElev)**2-R*R)+dist*.2+50;
      const aspect=width/height,Pm=M.persp(FOV,aspect,near,far),sh=lensShift(),Sm=new Float64Array([1,0,0,0,0,1,0,0,0,0,1,0,sh[0],sh[1],0,1]),vp=M.mul(Sm,M.mul(Pm,L.m));
      view={shift:sh,eye,tgt,right:L.x,up:L.y,fwd:mul(L.z,-1),vp,vp32:new Float32Array(vp),near,far,aspect,as,eyeC:(er-R)*(er+R),lift:Math.max(.02,(mode==='cockpit'?1:cam.dist)*.0008),eyeAlt};
    }
    function project(w){const c=M.xf(view.vp,w);if(c[3]<=1e-6)return null;return {x:(c[0]/c[3]*.5+.5)*width,y:(1-(c[1]/c[3]*.5+.5))*height,z:c[2]/c[3],w:c[3]};}
    function occluded(w){const e=view.eye,d=sub(w,e),L=len(d),dn=mul(d,1/L),b=dot(e,dn),c=view.eyeC,disc=b*b-c;if(disc<0)return false;const t=c/(-b+Math.sqrt(disc));return t>0&&t<L-.05;}
    const setMode=m=>{const was=mode;mode=m;host.classList.toggle('cockpit',m==='cockpit');if((was==='cockpit')!==(m==='cockpit'))flash();shiftCache=null;};
    function flash(){const f=$('p3fade');f.style.transition='none';f.classList.remove('go');f.style.opacity='.85';requestAnimationFrame(()=>{f.style.transition='opacity .5s';f.style.opacity='';f.classList.add('go');});}
    function setGoal(m,instant){
      if(!snap&&m!=='top'&&m!=='free')return;setMode(m);
      if(m==='cockpit'){ck.yaw=0;ck.pitch=-4*RAD;syncButtons();return;}
      const st=snap?currentState():null;
      if(st&&(m==='follow'||m==='chase'||m==='top')){const ll=toLL(st.u);goal.lat=ll[0];goal.lon=ll[1];}
      if(m==='follow'){goal.dist=clamp(cam.dist>1500||cam.dist<8?260:cam.dist,8,1500);goal.pitch=clamp(cam.pitch>80*RAD?38*RAD:cam.pitch,14*RAD,80*RAD);}
      if(m==='chase'){goal.dist=70;goal.pitch=13*RAD;goal.yaw=st.hdg;}
      if(m==='top'){goal.pitch=89.5*RAD;goal.dist=clamp(cam.dist,40,world?20000:6000);}
      if(m==='overview'){const pts=[st.u].concat(recorded.map(p=>p.u));if(dense)for(let i=0;i<dense.pts.length;i+=4)pts.push(dense.pts[i].u);
        let c=[0,0,0];for(const u of pts)c=add(c,u);c=norm(c);let rad=0;for(const u of pts)rad=Math.max(rad,arc(c,u)*R);
        const ll=toLL(c);goal.lat=ll[0];goal.lon=ll[1];goal.alt=0;rad=Math.max(rad,40);
        goal.dist=clamp(rad/Math.tan(FOV/2)*(width<height?2.3:1.6),80,24000);goal.pitch=rad>2500?70*RAD:58*RAD;
        if(dense){const a=unit(...route[0].coords),b=unit(...route[route.length-1].coords),f=frame(c),dv=sub(b,a);goal.yaw=Math.atan2(dot(dv,f.east),dot(dv,f.north))-Math.PI/2;}}
      if(instant){Object.assign(cam,goal);flying=0;}else flying=1;
      syncButtons();
    }
    function tick(dt){
      if(replay.on&&replay.playing&&recorded.length>1){replay.t+=dt*1000*replay.speed;const end=recorded[recorded.length-1].t;if(replay.t>=end){replay.t=end;replay.playing=false;syncReplay();}}
      if(orbitOn&&!interacting&&!reduceMotion()&&mode!=='cockpit')goal.yaw+=dt*(world?.05:.12);
      if(snap&&!world){const st=currentState(),as=FT*boost();
        if(mode==='follow'||mode==='chase'||mode==='top'){const ll=toLL(st.u);goal.lat=ll[0];goal.lon=ll[1];goal.alt=st.alt*as;}
        if(mode==='chase'&&!interacting){goal.yaw+=wrap180((st.hdg-goal.yaw)*DEG)*RAD*Math.min(1,dt*1.2);}
        if(mode==='cockpit'){const ll=toLL(st.u);cam.lat=goal.lat=ll[0];cam.lon=goal.lon=ll[1];cam.alt=goal.alt=st.alt*as;return;}}
      const k=flying?1-Math.exp(-dt*3.2):1-Math.exp(-dt*14);
      const a=unit(cam.lat,cam.lon),b=unit(goal.lat,goal.lon),m=slerp(a,b,k),ll=toLL(m);cam.lat=ll[0];cam.lon=ll[1];
      cam.alt=lerp(cam.alt,goal.alt,k);cam.dist=Math.exp(lerp(Math.log(cam.dist),Math.log(goal.dist),k));
      cam.yaw+=wrap180((goal.yaw-cam.yaw)*DEG)*RAD*k;cam.pitch=lerp(cam.pitch,goal.pitch,k);
      if(flying&&arc(a,b)*R<cam.dist*.002&&Math.abs(Math.log(cam.dist/goal.dist))<.01)flying=0;
    }

    // === render ===
    function sunVec(){
      if(S.light==='day'&&view)return norm(view.eye);if(S.light==='night'&&view)return mul(norm(view.eye),-1);
      const d=new Date(),start=Date.UTC(d.getUTCFullYear(),0,0),doy=(d-start)/864e5,g=2*Math.PI/365*(doy-1+(d.getUTCHours()-12)/24);
      const decl=.006918-.399912*Math.cos(g)+.070257*Math.sin(g)-.006758*Math.cos(2*g)+.000907*Math.sin(2*g);
      const eot=229.18*(.000075+.001868*Math.cos(g)-.032077*Math.sin(g)-.014615*Math.cos(2*g)-.040849*Math.sin(2*g));
      const mins=d.getUTCHours()*60+d.getUTCMinutes()+d.getUTCSeconds()/60;return unit(decl*DEG,-(mins+eot-720)/4);}
    function planeMatrix(u,alt,hdg,pitch,px,as){
      const f=frame(u),fwd0=add(mul(f.north,Math.cos(hdg)),mul(f.east,Math.sin(hdg))),fwd=norm(add(mul(fwd0,Math.cos(pitch)),mul(f.up,Math.sin(pitch)))),right=norm(cross(fwd,f.up)),up=cross(right,fwd);
      const W=mul(u,R+alt*as),dist=len(sub(W,view.eye)),s=Math.max(.035,dist*Math.tan(FOV/2)*2/height*px);
      return {M:new Float32Array([right[0]*s,right[1]*s,right[2]*s,0,fwd[0]*s,fwd[1]*s,fwd[2]*s,0,up[0]*s,up[1]*s,up[2]*s,0,W[0],W[1],W[2],1]),s,W,f,fwd0};
    }
    // Sun-projected ground shadow, shown as aircraft get low.
    function shadowMatrix(pm,alt,as,sun){
      const f=pm.f,sU=dot(sun,f.up);if(sU<.08)return null;const H=alt*as,sh=sub(sun,mul(f.up,sU)),r=norm(cross(pm.fwd0,f.up));
      const g=add(mul(f.up,R+view.lift*1.5),mul(sh,-H/sU)),s=pm.s;
      return new Float32Array([r[0]*s,r[1]*s,r[2]*s,0,pm.fwd0[0]*s,pm.fwd0[1]*s,pm.fwd0[2]*s,0,0,0,0,0,g[0],g[1],g[2],1]);
    }
    function render(now){
      if(!glOk)return;const dt=Math.min(.1,(now-(lastT||now))/1000);lastT=now;
      tick(dt);computeView();
      if(!texReady){gl.clearColor(0,0,0,1);gl.clear(gl.COLOR_BUFFER_BIT);return;}
      if(dirtyGeom)rebuild();refreshTraffic(false);updateLocal();
      const day=theme()==='day',pal=PAL[theme()],t=now/1000,sun=sunVec();
      gl.viewport(0,0,canvas.width,canvas.height);gl.disable(gl.CULL_FACE);
      gl.enable(gl.DEPTH_TEST);gl.depthFunc(gl.LEQUAL);gl.depthMask(true);gl.disable(gl.BLEND);
      gl.clearColor(0,0,0,1);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
      {const p=P.globe;gl.useProgram(p.p);gl.bindBuffer(gl.ARRAY_BUFFER,buf.quad);setAttr(p,'aP',2,2,0);const tanY=Math.tan(FOV/2),u=p.u,vs=visibleSpan();
        gl.uniform3f(u.uEye,...view.eye);gl.uniform3f(u.uRight,...view.right);gl.uniform3f(u.uUp,...view.up);gl.uniform3f(u.uFwd,...view.fwd);
        gl.uniform2f(u.uTan,tanY*view.aspect,tanY);gl.uniform2f(u.uShift,view.shift[0],view.shift[1]);gl.uniform1f(u.uEyeC,view.eyeC);gl.uniform1f(u.uNear,view.near);gl.uniform1f(u.uFar,view.far);
        gl.uniform3f(u.uSun,...sun);gl.uniform3f(u.uAtm,...pal.atm);gl.uniform3f(u.uSky0,...pal.sky0);gl.uniform3f(u.uSky1,...pal.sky1);gl.uniform3f(u.uGrid,...pal.grid);
        gl.uniform1f(u.uDay,day?1:0);gl.uniform1f(u.uSunOn,1);gl.uniform1f(u.uGridStep,vs>9000?30:vs>2500?10:vs>700?5:vs>160?1:vs>40?.25:.1);
        gl.uniform1f(u.uTime,t);gl.uniform1f(u.uLightsK,smooth((vs-400)/2600));
        gl.uniform1f(u.uLocalOn,local.on?1:0);gl.uniform1f(u.uLocalLonC,local.lonC);gl.uniform4f(u.uLocalRect,...local.rect);
        gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D,TEX.global);gl.uniform1i(u.uGlobal,0);
        gl.activeTexture(gl.TEXTURE1);gl.bindTexture(gl.TEXTURE_2D,TEX.local);gl.uniform1i(u.uLocal,1);
        gl.activeTexture(gl.TEXTURE2);gl.bindTexture(gl.TEXTURE_2D,TEX.lights);gl.uniform1i(u.uLights,2);
        gl.drawArrays(gl.TRIANGLE_STRIP,0,4);disableAll(p);}
      gl.depthMask(false);gl.enable(gl.BLEND);gl.blendFunc(gl.SRC_ALPHA,gl.ONE_MINUS_SRC_ALPHA);
      const addB=()=>gl.blendFunc(gl.SRC_ALPHA,gl.ONE),normB=()=>gl.blendFunc(gl.SRC_ALPHA,gl.ONE_MINUS_SRC_ALPHA);
      const pulse=reduceMotion()?.5:(t%2.4)/2.4,rc=day?[.03,.57,.7]:[.13,.83,.93];
      if(S.airports&&!world||S.airports&&world)drawPoints(buf.aps,{mode:3,ground:true,min:.8,max:1.4});
      const st=snap&&!world?currentState():null,acW=st?acWorld(st,view.as):null;
      if(st){
        const rings=[],ring=(u,rad,c)=>{const f=frame(u),pts=[];for(let k=0;k<=72;k++){const a=k/72*Math.PI*2,d=add(mul(f.east,Math.cos(a)*rad/R),mul(f.north,Math.sin(a)*rad/R));pts.push({u:norm(add(u,d)),a:0,c,d:0});}rings.push(pts);};
        const rr=view.eyeAlt*.03+cam.dist*.012;
        if(mode!=='cockpit'){ring(st.u,rr*(.4+pulse*1.6),[rc[0],rc[1],rc[2],(1-pulse)*.8]);ring(st.u,rr*.35,[rc[0],rc[1],rc[2],.5]);}
        if(dense){ring(unit(...route[0].coords),rr*(.5+pulse*1.2),[.2,.83,.6,(1-pulse)*.7]);ring(unit(...route[route.length-1].coords),rr*(.5+((pulse+.5)%1)*1.2),[.96,.45,.71,(1-((pulse+.5)%1))*.7]);}
        const ringB=lineBatch(rings);drawLines(ringB,{w:1.6,ground:true});freeB(ringB);
        drawLines(buf.shadow,{w:3,ground:true});
      }
      if(trafficOn){drawLines(buf.stalks,{w:1});if(S.trails)drawLines(buf.ttrails,{w:1.8,a:.8});}
      if(st){
        if(curtainOn&&buf.curtain&&buf.curtain.count){const p=P.curt;gl.useProgram(p.p);gl.bindBuffer(gl.ARRAY_BUFFER,buf.curtain.v);
          setAttr(p,'aU',4,9,0);setAttr(p,'aT',1,9,4);setAttr(p,'aD',1,9,5);setAttr(p,'aCol',3,9,6);
          gl.uniformMatrix4fv(p.u.uVP,false,view.vp32);gl.uniform1f(p.u.uAS,view.as);gl.uniform1f(p.u.uLift,view.lift);gl.uniform1f(p.u.uA,day?.34:.42);gl.uniform1f(p.u.uDay,day?1:0);
          gl.uniform1f(p.u.uStripe,Math.max(2,visibleSpan()/45));gl.drawArrays(gl.TRIANGLES,0,buf.curtain.count/9);disableAll(p);}
        drawLines(buf.stems,{w:1.2});drawLines(buf.est,{w:2.6,a:.95,dash:visibleSpan()/80});
        const dash=visibleSpan()/55,pb=mode==='cockpit'?buf.planCk:buf.plan;addB();drawLines(pb,{w:7,glow:true,a:day?.12:.25});normB();
        drawLines(pb,{w:2.4,a:.95,dash,off:reduceMotion()?0:-t*dash*.9});
        addB();drawLines(buf.beams,{w:16,glow:true,a:.8});drawLines(buf.beams,{w:3,a:.9});normB();
        const last=recorded[recorded.length-1];let conn=null;
        if(last&&!replay.on&&mode!=='cockpit'){const c1=altRGB(last.alt),c2=altRGB(st.alt);conn=lineBatch([[{u:last.u,a:last.alt,c:[c1[0],c1[1],c1[2],1],d:0},{u:st.u,a:st.alt,c:[c2[0],c2[1],c2[2],1],d:0}]]);}
        addB();drawLines(buf.trail,{w:14,glow:true,a:day?.35:.55});drawLines(conn,{w:14,glow:true,a:day?.35:.55});normB();
        drawLines(buf.trail,{w:3.4});drawLines(conn,{w:3.4});freeB(conn);
        if(mode!=='cockpit'){const dc=day?[.03,.4,.55]:[.6,.8,.95];const drop=lineBatch([[{u:st.u,a:0,c:[dc[0],dc[1],dc[2],.05],d:0},{u:st.u,a:st.alt,c:[dc[0],dc[1],dc[2],.75],d:1}]]);drawLines(drop,{w:1.3});freeB(drop);}
      }
      gl.enable(gl.DEPTH_TEST);
      if(trafficOn)drawPoints(buf.traffic,{mode:0,min:.5,max:1.4});
      if(st){drawPoints(buf.wps,{mode:2,min:.8,max:1.3});addB();drawPoints(buf.apts,{mode:1,min:1.5,max:3});normB();drawPoints(buf.apts,{mode:0,min:.7,max:1.1});
        if(hoverS!=null&&dense){const hp=profileAt(hoverS);if(hp){const hb=pointBatch([{u:hp.u,a:hp.alt,c:[1,1,1,1],s:9}]);addB();drawPoints(hb,{mode:1,min:1.5,max:2.5});normB();drawPoints(hb,{mode:0,min:1,max:1.6});freeB(hb);}}
        if(mode!=='cockpit'){const glowB=pointBatch([{u:st.u,a:st.alt,c:[rc[0],rc[1],rc[2],.9],s:30}]);addB();drawPoints(glowB,{mode:1,min:1.2,max:2.2});normB();freeB(glowB);}}
      // Shadows (blended), then solid meshes
      const vsFpm=verticalSpeed(),pitchOf=(v,gs)=>clamp(Math.atan2(v/60*view.as,Math.max(.01,gs*NM/3600))*.8,-.5,.5);
      const meshes=[];
      if(st&&mode!=='cockpit'){const pm=planeMatrix(st.u,st.alt,st.hdg,pitchOf(vsFpm,st.gs),26,view.as);meshes.push({pm,alt:st.alt,col:day?[.05,.25,.4]:[.93,.97,1],own:true});}
      if(trafficOn&&S.models)for(const tr of near){if(tr.gs<30&&tr.alt<100&&cam.dist>400)continue;const w=mul(tr.u,R+tr.alt*view.as);const sp=project(w);if(!sp||sp.x<-50||sp.y<-50||sp.x>width+50||sp.y>height+50)continue;
        const pm=planeMatrix(tr.u,tr.alt,tr.hdg,0,13,view.as);meshes.push({pm,alt:tr.alt,col:tr.c.map(v=>v*.85+.12),tr});}
      if(S.shadows){gl.depthMask(false);for(const m of meshes){if(m.alt>6000)continue;const sm=shadowMatrix(m.pm,m.alt,view.as,sun);if(sm)drawMesh(sm,[0,0,0],[0,0,0],clamp(.45*(1-m.alt/6000),.05,.45));}}
      gl.disable(gl.BLEND);gl.depthMask(true);
      for(const m of meshes)drawMesh(m.pm.M,m.col,m.own?rc:[1,1,1]);
      placeLabels(st,acW);drawInstruments(st);
      if(now-(drawMini.t||0)>250){drawMini.t=now;drawMini(st);}
    }
    function loop(now){raf=0;if(!active||!visible||document.hidden||!options.visible())return;if(!recDrive)render(now);raf=requestAnimationFrame(loop);}
    function start(){if(!raf&&active)raf=requestAnimationFrame(loop);}
    function stop(){if(raf)cancelAnimationFrame(raf);raf=0;lastT=0;}
    function verticalSpeed(){const n=recorded.length;if(n<2)return 0;let a=recorded[n-1],b=null;for(let k=n-2;k>=0&&k>=n-4;k--){if(recorded[k+1].gap)break;b=recorded[k];}
      if(!b||a.t===b.t)return 0;return (a.alt-b.alt)/((a.t-b.t)/60000);}

    // === labels (HTML, greedily decluttered) ===
    const pool=new Map();
    function lbl(key,cls,html){let e=pool.get(key);if(!e){e=document.createElement('div');e.className='p3-lbl';e.appendChild(document.createElement('div'));labelsEl.appendChild(e);pool.set(key,e);e._h='';}
      if(e.firstChild.className!==cls)e.firstChild.className=cls;if(e._h!==html){e.firstChild.innerHTML=html;e._h=html;}e._used=true;return e;}
    const placeAt=(e,s)=>{e.style.transform=`translate3d(${Math.round(s.x)}px,${Math.round(s.y)}px,0)`;};
    function trafficLabel(t){const p=t.p,fp=p.flight_plan||{};
      if(S.labels==='cs')return {h:esc(p.callsign),w:p.callsign.length*6.6+16,hh:18};
      if(S.labels==='csalt')return {h:`${esc(p.callsign)}<small>${fmtFt(t.alt)}</small>`,w:Math.max(p.callsign.length*6.6,52)+16,hh:30};
      return {h:`${esc(p.callsign)}<small>${fmtFt(t.alt)} · ${Math.round(t.gs)} kt</small><small>${esc((fp.aircraft_short||'').split('/')[0])} ${esc(fp.departure||'')}${fp.arrival?'→'+esc(fp.arrival):''}</small>`,w:Math.max(p.callsign.length*6.6,110)+16,hh:42};}
    function placeLabels(st,acW){
      for(const e of pool.values())e._used=false;recAc=null;
      const boxes=[];const fits=(x,y,w,h)=>{if(x<4||y<4||x+w>width-4||y+h>height-4)return false;const b=[x,y,x+w,y+h];if(boxes.some(o=>b[0]<o[2]&&b[2]>o[0]&&b[1]<o[3]&&b[3]>o[1]))return false;boxes.push(b);return true;};
      if(st&&mode!=='cockpit'){const p=snap.p,acS=project(acW);if(acS&&!occluded(acW))recAc=acS;
        if(acS&&!occluded(acW)){const e=lbl('ac','p3-glass p3-tag',`${esc(p.callsign)}<small>${fmtFt(st.alt)} · ${Math.round(st.gs)} kt${replay.on?' · replay':''}</small>`);e.firstChild.style.setProperty('--p3c',cssRGB(altRGB(st.alt)));
          placeAt(e,acS);boxes.push([acS.x,acS.y-24,acS.x+150,acS.y+24]);}}
      if(st&&dense){[[0,'dep','Departure'],[route.length-1,'arr','Arrival']].forEach(([i,c,tt])=>{const r=route[i],w=mul(unit(...r.coords),R+view.lift);const s=project(w);
        if(s&&!occluded(w)&&fits(s.x-35,s.y-52,70,40))placeAt(lbl('apt'+c,'p3-glass p3-apt '+c,`${esc(r.ident)}<small>${tt}</small>`),s);});}
      // Traffic labels: nearest first, dropped when they would overlap.
      if(trafficOn&&S.labels!=='off'){let n=0;const max=S.labels==='full'?18:S.labels==='csalt'?32:45;
        for(const t of near){if(n>=max)break;const w=mul(t.u,R+t.alt*view.as+view.lift);const s=project(w);if(!s||occluded(w))continue;const L=trafficLabel(t);
          if(!fits(s.x+10,s.y-L.hh/2,L.w,L.hh))continue;const e=lbl('t'+t.k,'p3-tl',L.h);e.firstChild.style.setProperty('--p3c',cssRGB(t.c));e.firstChild.onclick=ev=>{ev.stopPropagation();showCard('t',t,s);};placeAt(e,s);n++;}}
      // Active airports: busiest first, detail grows as you zoom in.
      if(S.airports){const vs=visibleSpan(),max=vs>8000?10:vs>2500?16:24;let n=0;const c=unit(cam.lat,cam.lon);
        for(const a of airports){if(n>=max)break;if(!world&&arc(a.u,c)*R>vs*1.3)continue;const w=mul(a.u,R+view.lift);const s=project(w);if(!s||occluded(w))continue;
          const detail=vs<2500,wd=detail?92:40;if(!fits(s.x-wd/2,s.y-26,wd,18))continue;
          const e=lbl('a'+a.icao,'p3-ap-pin',`${esc(a.icao)}${detail?`<small>${a.dep}↑ ${a.arr}↓${a.atc&&a.atc.length?' · ATC':''}</small>`:''}`);e.firstChild.onclick=ev=>{ev.stopPropagation();showCard('a',a,s);};placeAt(e,s);n++;}}
      if(st&&S.cities&&mode!=='cockpit'){
        if(profile&&plan&&dense){
          for(const m of [['toc',plan.toc,'Top of climb'],['tod',plan.tod,'Top of descent']]){if(!(m[1]>0&&m[1]<dense.total))continue;const pa=profileAt(m[1]);if(!pa)continue;const w=mul(pa.u,R+pa.alt*view.as);const s=project(w);
            if(s&&!occluded(w)&&fits(s.x-45,s.y-32,90,20))placeAt(lbl(m[0],'p3-mark',m[2]),s);}
          const step=Math.max(1,Math.ceil(profile.wps.length/40));let n=0;
          for(let k=0;k<profile.wps.length&&n<16;k+=step){const q=profile.wps[k];const w=mul(q.u,R+q.a*view.as);const s=project(w);if(!s||occluded(w))continue;
            const ww=q.ident.length*7+12;if(fits(s.x-ww/2,s.y-25,ww,18)){placeAt(lbl('wp'+q.ident+k,'p3-wp',esc(q.ident)),s);n++;}}}}
      if(S.cities){prepGeo(options.geo);const vs=visibleSpan();let cn=0;const c=unit(cam.lat,cam.lon);
        if(vs<6000)for(const l of GEO.labels){if(!l.city||cn>=14)continue;if(l.pri>(vs>2500?4:vs>900?5:vs>250?6:9))continue;const u=unit(l.lat,l.lon);if(arc(u,c)*R>vs*1.2)continue;
          const w=mul(u,R);const s=project(w);if(!s||occluded(w))continue;if(fits(s.x+4,s.y-8,l.name.length*6.2+14,16)){placeAt(lbl('c'+l.name,'p3-city',esc(/[a-z]/.test(l.name)?l.name:l.name.toLowerCase().replace(/(^|[\s\-'])(\p{L})/gu,(m,a,b)=>a+b.toUpperCase()))),s);cn++;}}}
      for(const [k,e] of pool){if(!e._used){e.remove();pool.delete(k);}}
      if(cardFor&&!cardEl.hidden){const w=cardFor.kind==='t'?mul(cardFor.o.u,R+cardFor.o.alt*view.as):mul(cardFor.o.u,R);const s=project(w);if(s&&width>760)posCard(s);}
    }
    // === info cards (traffic / airport) ===
    function posCard(s){const cw=250,ch=cardEl.offsetHeight||180;let x=s.x+18,y=s.y-ch/2;if(x+cw>width-70)x=s.x-cw-18;cardEl.style.left=clamp(x,10,width-cw-10)+'px';cardEl.style.top=clamp(y,10,height-ch-10)+'px';}
    function showCard(kind,o,s){
      cardFor={kind,o};let h='';
      if(kind==='t'){const p=o.p,fp=p.flight_plan||{};
        h=`<button class="x" aria-label="Close">${ICON.close}</button><h4>${esc(p.callsign)} <span class="p3-chip net">${esc(p._network||'VATSIM')}</span></h4>
          <dl><dt>Route</dt><dd>${esc(fp.departure||'-')} → ${esc(fp.arrival||'-')}</dd><dt>Aircraft</dt><dd>${esc((fp.aircraft_short||fp.aircraft||'-').split('/')[0])}</dd>
          <dt>Altitude</dt><dd style="color:${cssRGB(o.c)}">${fmtFt(o.alt)}</dd><dt>Speed</dt><dd>${Math.round(o.gs)} kt</dd><dt>Heading</dt><dd>${String(Math.round(o.hdg*DEG+360)%360).padStart(3,'0')}°</dd>
          ${p.name?`<dt>Pilot</dt><dd>${esc(p.name)}</dd>`:''}</dl>${options.select?`<button class="p3-go" data-go>Go To Aircraft</button>`:''}`;}
      else{h=`<button class="x" aria-label="Close">${ICON.close}</button><h4>${esc(o.icao)}</h4><dl><dt>Departures Filed</dt><dd>${o.dep}</dd><dt>Arrivals Filed</dt><dd>${o.arr}</dd>
          <dt>ATC Online</dt><dd>${o.atc&&o.atc.length?o.atc.map(a=>esc(a)).join('<br>'):'None'}</dd></dl>${options.airportBoard?`<button class="p3-go" data-board>Departures &amp; Arrivals Board</button>`:''}`;}
      cardEl.innerHTML=h;cardEl.hidden=false;posCard(s);
      cardEl.querySelector('.x').onclick=()=>{cardEl.hidden=true;cardFor=null;};
      const go=cardEl.querySelector('[data-go]');if(go)go.onclick=()=>{cardEl.hidden=true;cardFor=null;selectTraffic(o.p);};
      const bd=cardEl.querySelector('[data-board]');if(bd)bd.onclick=()=>{cardEl.hidden=true;cardFor=null;options.airportBoard(o.icao);};
    }
    function selectTraffic(p){if(!options.select)return;worldLocked=false;world=false;host.classList.remove('world');replay.on=false;syncReplay();options.select(p);}

    // === cockpit instruments (HUD-style heading, speed and altitude tapes) ===
    function drawInstruments(st){
      const c=$('p3inst');if(mode!=='cockpit'||!st){if(c._on){c.getContext('2d').clearRect(0,0,c.width,c.height);c._on=false;}return;}c._on=true;
      const r=Math.min(2,window.devicePixelRatio||1);if(c.width!==Math.round(width*r)||c.height!==Math.round(height*r)){c.width=Math.round(width*r);c.height=Math.round(height*r);}
      const x=c.getContext('2d');x.setTransform(r,0,0,r,0,0);x.clearRect(0,0,width,height);
      const dayT=theme()==='day',G=dayT?'#08743a':'#7df9b0',cx=width/2,cy=height*.52,sm=width<761,k=sm?.8:1;
      x.strokeStyle=G;x.fillStyle=G;x.lineWidth=dayT?1.6:1.4;x.shadowColor=dayT?'rgba(255,255,255,.95)':'rgba(0,0,0,.75)';x.shadowBlur=4;x.font=`600 ${11*k}px "SF Mono",SFMono-Regular,Menlo,monospace`;x.textBaseline='middle';
      const pxPerDeg=(height/2)/Math.tan(FOV/2)*RAD; // small-angle pixels per degree
      // Pitch ladder + horizon relative to the look direction (the sim feed has no roll, so it stays level)
      x.save();x.beginPath();x.rect(cx-190*k,cy-170*k,380*k,340*k);x.clip();
      for(let d=-20;d<=20;d+=5){const y=cy-(d-ck.pitch*DEG)*pxPerDeg;if(y<cy-170*k||y>cy+170*k)continue;const w=d===0?170*k:60*k;
        x.setLineDash(d<0?[6,5]:[]);x.beginPath();x.moveTo(cx-w,y);x.lineTo(cx-(d?22*k:0),y);x.moveTo(cx+(d?22*k:0),y);x.lineTo(cx+w,y);x.stroke();x.setLineDash([]);
        if(d){x.textAlign='right';x.fillText(Math.abs(d),cx-w-6,y);x.textAlign='left';x.fillText(Math.abs(d),cx+w+6,y);}}
      x.restore();
      // Boresight / flight-path marker
      const vs=verticalSpeed(),fpa=Math.atan2(vs*FT/60,Math.max(.01,st.gs*NM/3600))*DEG,fy=cy-(fpa-ck.pitch*DEG)*pxPerDeg,fx=cx-ck.yaw*DEG*pxPerDeg;
      x.beginPath();x.arc(fx,fy,6*k,0,Math.PI*2);x.moveTo(fx-6*k,fy);x.lineTo(fx-18*k,fy);x.moveTo(fx+6*k,fy);x.lineTo(fx+18*k,fy);x.moveTo(fx,fy-6*k);x.lineTo(fx,fy-13*k);x.stroke();
      // Heading tape
      const hdg=(st.hdg*DEG+ck.yaw*DEG+720)%360,tw=(sm?220:300),ty=18;
      x.save();x.beginPath();x.rect(cx-tw/2,ty-4,tw,40);x.clip();x.textAlign='center';
      for(let d=Math.floor(hdg-30);d<=hdg+30;d++){if(d%5)continue;const px=cx+(d-hdg)*tw/60;const big=d%10===0;x.beginPath();x.moveTo(px,ty+22);x.lineTo(px,ty+(big?12:17));x.stroke();
        if(big){const v=((d%360)+360)%360;x.fillText(v%30===0?(['N','030','060','E','120','150','S','210','240','W','300','330'][v/30]):String(v).padStart(3,'0'),px,ty+4);}}
      x.restore();x.beginPath();x.moveTo(cx,ty+24);x.lineTo(cx-5,ty+31);x.lineTo(cx+5,ty+31);x.closePath();x.fill();
      x.textAlign='center';x.fillText(String(Math.round(hdg)%360).padStart(3,'0')+'°',cx,ty+42);
      // Tapes
      const th=(sm?180:260)*1,tape=(side,val,step,label,fmt,box)=>{const X=side<0?cx-(sm?150:240)*k:cx+(sm?150:240)*k,top=cy-th/2;
        x.save();x.beginPath();x.rect(X-40,top,80,th);x.clip();const per=th/(step*8);x.textAlign=side<0?'right':'left';
        for(let v=Math.floor((val-step*5)/step)*step;v<=val+step*5;v+=step){if(v<0)continue;const y=cy-(v-val)*per;x.beginPath();x.moveTo(X,y);x.lineTo(X+side*-8,y);x.stroke();
          if((v/step)%2===0)x.fillText(fmt(v),X+side*-12,y);}
        x.restore();x.beginPath();x.moveTo(X,top);x.lineTo(X,top+th);x.stroke();
        const bw=box,bx=side<0?X-bw-14:X+14;x.fillStyle=dayT?'rgba(255,255,255,.75)':'rgba(0,0,0,.55)';x.fillRect(bx,cy-12,bw,24);x.strokeRect(bx,cy-12,bw,24);x.fillStyle=G;
        x.textAlign='center';x.font=`700 ${13*k}px "SF Mono",SFMono-Regular,Menlo,monospace`;x.fillText(fmt(Math.round(val),true),bx+bw/2,cy);x.font=`600 ${11*k}px "SF Mono",SFMono-Regular,Menlo,monospace`;
        x.fillText(label,bx+bw/2,top-12);};
      tape(-1,st.gs,10,'GS kt',(v)=>String(v),58);
      tape(1,st.alt,100,st.alt>=18000?'FL':'ALT ft',(v,b)=>st.alt>=18000&&b?'FL'+String(Math.round(v/100)).padStart(3,'0'):String(Math.round(v)),70);
      // Vertical speed + readouts
      const vsTxt=Math.abs(vs)<150?'LEVEL':(vs>0?'▲ ':'▼ ')+Math.abs(Math.round(vs/50)*50).toLocaleString();
      const X2=cx+(sm?150:240)*k+14,bY=cy+th/2+18;x.textAlign='left';x.fillText('V/S '+vsTxt,X2,bY);x.textAlign='right';x.fillText('HDG '+String(Math.round(st.hdg*DEG+360)%360).padStart(3,'0'),cx-(sm?150:240)*k-14,bY);
      x.shadowBlur=0;
    }
    // === moving map ===
    function drawMini(st){
      const box=$('p3mini');const show=S.minimap&&!world&&st&&width>760;box.hidden=!show;if(!show)return;
      const b=miniC.getBoundingClientRect(),r=Math.min(2,window.devicePixelRatio||1);if(miniC.width!==Math.round(b.width*r)){miniC.width=Math.round(b.width*r);miniC.height=Math.round(b.height*r);}
      const x=miniC.getContext('2d'),W=b.width,H=b.height,pal=PAL[theme()];x.setTransform(r,0,0,r,0,0);
      const [lat0,lon0]=toLL(st.u),kx=Math.cos(lat0*RAD)*111.2,ky=111.2,sc=(W/2-6)/miniRange;
      const P2=(lat,lon)=>[W/2+wrap180(lon-lon0)*kx*sc,H/2-(lat-lat0)*ky*sc];
      x.fillStyle=pal.sea;x.fillRect(0,0,W,H);prepGeo(options.geo);
      const dLat=miniRange/ky*1.1,dLon=miniRange/Math.max(10,kx)*1.1;x.fillStyle=pal.land;x.strokeStyle=pal.coast;x.lineWidth=.8;
      for(const f of GEO.land){const bb=f.box;if(bb[3]<lat0-dLat||bb[1]>lat0+dLat)continue;const l0=wrap180(bb[0]-lon0),l1=l0+(bb[2]-bb[0]);if((l1<-dLon||l0>dLon)&&(bb[2]-bb[0])<300)continue;
        x.beginPath();for(const rg of f.rings){const n=rg.length>>1;for(let i=0;i<n;i++){const q=P2(rg[i*2+1],rg[i*2]);i?x.lineTo(q[0],q[1]):x.moveTo(q[0],q[1]);}x.closePath();}x.fill('evenodd');x.stroke();}
      if(dense){x.strokeStyle=theme()==='day'?'#0891b2':'#22d3ee';x.setLineDash([4,4]);x.lineWidth=1.4;x.beginPath();dense.pts.forEach((q,i)=>{const ll=toLL(q.u),p=P2(ll[0],ll[1]);i?x.lineTo(p[0],p[1]):x.moveTo(p[0],p[1]);});x.stroke();x.setLineDash([]);}
      x.lineWidth=2.2;for(let k=1;k<recorded.length;k++){if(recorded[k].gap)continue;const a=toLL(recorded[k-1].u),c=toLL(recorded[k].u),pa=P2(a[0],a[1]),pc=P2(c[0],c[1]);x.strokeStyle=cssRGB(altRGB(recorded[k].alt));x.beginPath();x.moveTo(pa[0],pa[1]);x.lineTo(pc[0],pc[1]);x.stroke();}
      for(const t of near){const ll=toLL(t.u),p=P2(ll[0],ll[1]);if(Math.hypot(p[0]-W/2,p[1]-H/2)>W/2)continue;x.fillStyle=cssRGB(t.c);x.beginPath();x.arc(p[0],p[1],2,0,7);x.fill();}
      x.strokeStyle=theme()==='day'?'rgba(15,23,42,.18)':'rgba(255,255,255,.14)';x.lineWidth=1;x.beginPath();x.arc(W/2,H/2,W/4,0,7);x.stroke();
      x.save();x.translate(W/2,H/2);x.rotate(st.hdg);x.fillStyle=theme()==='day'?'#0f172a':'#fff';x.beginPath();[[0,-9],[2,-2],[8,2],[8,4],[2,2],[1.5,6],[4,8],[4,9],[0,8],[-4,9],[-4,8],[-1.5,6],[-2,2],[-8,4],[-8,2],[-2,-2]].forEach(([a,b],i)=>i?x.lineTo(a,b):x.moveTo(a,b));x.closePath();x.fill();x.restore();
      x.fillStyle=theme()==='day'?'#334155':'#cbd5e1';x.font='600 9px Inter,system-ui';x.textAlign='center';x.fillText('N',W/2,12);x.fillText(Math.round(miniRange/NM)+' nm',W/2,H-30);
    }

    // === vertical profile (altitude or speed) ===
    function profileAt(s){if(!dense||!profile)return null;s=clamp(s,0,dense.total);let alt=null,kind='Planned',gs=null;
      const rec=profile.rec;if(rec.length>1&&s>=rec[0][0]-1&&s<=rec[rec.length-1][0]+1){for(let k=1;k<rec.length;k++){if(rec[k][0]>=s){const a=rec[k-1],b=rec[k],f=b[0]>a[0]?clamp((s-a[0])/(b[0]-a[0]),0,1):0;alt=lerp(a[1],b[1],f);gs=lerp(a[3]||0,b[3]||0,f);kind='Live trail';break;}}}
      const pick=(arr,lab)=>{if(alt!=null||arr.length<2||s<arr[0][0]||s>arr[arr.length-1][0])return;for(let k=1;k<arr.length;k++)if(arr[k][0]>=s){const a=arr[k-1],b=arr[k],f=b[0]>a[0]?(s-a[0])/(b[0]-a[0]):0;alt=lerp(a[1],b[1],f);kind=lab;return;}};
      pick(profile.est,'Estimated');pick(profile.plan,'Planned');if(alt==null)return null;return {u:pointAtS(s),alt,kind,s,gs};}
    function drawProfile(){
      if(world)return;const c=profCanvas,b=c.getBoundingClientRect();if(b.width<10||b.height<10)return;const r=Math.min(2,window.devicePixelRatio||1);
      if(c.width!==Math.round(b.width*r)||c.height!==Math.round(b.height*r)){c.width=Math.round(b.width*r);c.height=Math.round(b.height*r);}
      const x=c.getContext('2d');x.setTransform(r,0,0,r,0,0);x.clearRect(0,0,b.width,b.height);
      const cs=getComputedStyle(host),t2=cs.getPropertyValue('--t2').trim()||'#94a3b8',t1=cs.getPropertyValue('--t1').trim()||'#e2e8f0',acc=cs.getPropertyValue('--acc').trim()||'#22d3ee';
      const W=b.width,H=b.height,padL=38,padR=10,padT=6,padB=16,pw=W-padL-padR,ph=H-padT-padB,info=$('p3profInfo');
      host.querySelectorAll('.p3-key').forEach((k,i)=>{k.style.display=(i>0&&!dense)||profMode==='spd'&&i>0?'none':'';});
      const spd=profMode==='spd';
      if(!dense||!profile){
        const rec=recorded;info.textContent=rec.length>1?(spd?'Ground speed over time':'No flight plan · altitude over time'):'Waiting for flight plan and trail…';if(rec.length<2)return;
        const t0=rec[0].t,t1_=rec[rec.length-1].t,val=p=>spd?p.gs:p.alt,maxA=Math.max(spd?200:5000,...rec.map(val))*1.15,Yc=a=>padT+ph-Math.max(0,a)/maxA*ph,Xc=t=>padL+(t-t0)/Math.max(1,t1_-t0)*pw;
        grid(x,padL,padT,pw,ph,maxA,t2,spd);x.lineWidth=2.2;
        for(let k=1;k<rec.length;k++){if(rec[k].gap)continue;x.strokeStyle=spd?acc:cssRGB(altRGB(rec[k].alt));x.beginPath();x.moveTo(Xc(rec[k-1].t),Yc(val(rec[k-1])));x.lineTo(Xc(rec[k].t),Yc(val(rec[k])));x.stroke();}
        if(replay.on){const px=Xc(replay.t);x.strokeStyle=t1;x.globalAlpha=.6;x.beginPath();x.moveTo(px,padT);x.lineTo(px,padT+ph);x.stroke();x.globalAlpha=1;}
        return;}
      const tot=dense.total,rc=profile.rec;
      const maxA=spd?Math.max(250,plan&&plan.tas||0,...rc.map(p=>p[3]||0))*1.2:Math.max(plan?plan.peak:0,...rc.map(p=>p[1]),profile.ac?profile.ac[1]:0,8000)*1.18;
      const X=s=>padL+s/tot*pw,Y=a=>padT+ph-Math.max(0,a)/maxA*ph;
      grid(x,padL,padT,pw,ph,maxA,t2,spd);
      x.font='600 8.5px "SF Mono",SFMono-Regular,Menlo,monospace';x.textAlign='center';x.fillStyle=t2;let lastX=-1e9;
      for(const q of profile.wps){const px=X(q.s);x.globalAlpha=.25;x.fillRect(px,padT+ph,1,3);x.globalAlpha=.6;if(px-lastX>46&&px>padL+46&&px<W-56){x.fillText(q.ident,px,H-4);lastX=px;}}
      x.globalAlpha=1;x.textAlign='left';x.fillStyle=t1;x.font='700 9.5px "SF Mono",SFMono-Regular,Menlo,monospace';x.fillText(route[0].ident,padL+2,H-4);x.textAlign='right';x.fillText(route[route.length-1].ident,W-padR,H-4);
      if(spd){
        if(plan&&plan.tas){x.setLineDash([6,4]);x.strokeStyle=acc;x.globalAlpha=.8;x.beginPath();x.moveTo(padL,Y(plan.tas));x.lineTo(W-padR,Y(plan.tas));x.stroke();x.setLineDash([]);x.globalAlpha=1;x.fillStyle=acc;x.font='600 8.5px Inter,system-ui';x.textAlign='left';x.fillText('Filed TAS '+plan.tas+' kt',padL+4,Y(plan.tas)-4);}
        const g=x.createLinearGradient(0,padT,0,padT+ph);g.addColorStop(0,acc+'44');g.addColorStop(1,acc+'00');
        if(rc.length>1){x.beginPath();x.moveTo(X(rc[0][0]),Y(0));rc.forEach(p=>x.lineTo(X(p[0]),Y(p[3]||0)));x.lineTo(X(rc[rc.length-1][0]),Y(0));x.closePath();x.fillStyle=g;x.fill();
          x.beginPath();rc.forEach((p,k)=>k?x.lineTo(X(p[0]),Y(p[3]||0)):x.moveTo(X(p[0]),Y(p[3]||0)));x.strokeStyle=acc;x.lineWidth=2.4;x.stroke();}
        info.textContent='Ground speed · knots';
      }else{
        const pl=profile.plan;if(pl.length>1){const g=x.createLinearGradient(0,padT,0,padT+ph);g.addColorStop(0,acc+'40');g.addColorStop(1,acc+'00');
          x.beginPath();x.moveTo(X(pl[0][0]),Y(0));pl.forEach(p=>x.lineTo(X(p[0]),Y(p[1])));x.lineTo(X(pl[pl.length-1][0]),Y(0));x.closePath();x.fillStyle=g;x.fill();
          x.beginPath();pl.forEach((p,k)=>k?x.lineTo(X(p[0]),Y(p[1])):x.moveTo(X(p[0]),Y(p[1])));x.setLineDash([6,4]);x.strokeStyle=acc;x.lineWidth=1.6;x.stroke();x.setLineDash([]);}
        const es=profile.est;if(es.length>1){x.beginPath();es.forEach((p,k)=>k?x.lineTo(X(p[0]),Y(p[1])):x.moveTo(X(p[0]),Y(p[1])));x.setLineDash([2,3]);x.strokeStyle=t2;x.globalAlpha=.8;x.lineWidth=1.4;x.stroke();x.setLineDash([]);x.globalAlpha=1;}
        if(rc.length>1){const g=x.createLinearGradient(0,padT,0,padT+ph);g.addColorStop(0,'rgba(251,113,133,.30)');g.addColorStop(.5,'rgba(52,211,153,.18)');g.addColorStop(1,'rgba(56,189,248,0)');
          x.beginPath();x.moveTo(X(rc[0][0]),Y(0));rc.forEach(p=>x.lineTo(X(p[0]),Y(p[1])));x.lineTo(X(rc[rc.length-1][0]),Y(0));x.closePath();x.fillStyle=g;x.fill();
          x.lineWidth=2.6;x.lineCap='round';for(let k=1;k<rc.length;k++){x.strokeStyle=cssRGB(altRGB(rc[k][1]));x.beginPath();x.moveTo(X(rc[k-1][0]),Y(rc[k-1][1]));x.lineTo(X(rc[k][0]),Y(rc[k][1]));x.stroke();}}
        if(plan){x.font='600 8px Inter,system-ui,sans-serif';x.fillStyle=t2;x.textAlign='center';
          for(const [s,l] of [[plan.toc,'T/C'],[plan.tod,'T/D']]){if(s<=0||s>=tot)continue;const px=X(s);x.globalAlpha=.35;x.fillRect(px,padT,1,ph);x.globalAlpha=.85;x.fillText(l,px,padT+8);}x.globalAlpha=1;}
        info.textContent=`${Math.round(tot/NM).toLocaleString()} nm · cruise ${fmtFt(plan?plan.cruise:0)}`;
      }
      // aircraft or replay marker
      let mk=profile.ac?[profile.ac[0],spd?(snap.p.groundspeed||0):profile.ac[1]]:null;
      if(replay.on){const st=currentState(),at=alongTrack(st.u);if(at)mk=[at.s,spd?st.gs:st.alt];}
      if(mk){const px=X(mk[0]),py=Y(mk[1]);x.strokeStyle=acc;x.globalAlpha=.5;x.beginPath();x.moveTo(px,padT);x.lineTo(px,padT+ph);x.stroke();x.globalAlpha=1;
        x.beginPath();x.arc(px,py,8,0,Math.PI*2);x.fillStyle=acc+'33';x.fill();x.beginPath();x.arc(px,py,3.6,0,Math.PI*2);x.fillStyle='#fff';x.fill();x.lineWidth=2;x.strokeStyle=acc;x.stroke();}
      if(hoverS!=null){const hp=profileAt(hoverS);if(hp){const v=spd?hp.gs:hp.alt;if(v!=null){const px=X(hoverS),py=Y(v);x.strokeStyle=t1;x.globalAlpha=.4;x.beginPath();x.moveTo(px,padT);x.lineTo(px,padT+ph);x.stroke();x.globalAlpha=1;x.beginPath();x.arc(px,py,3.5,0,Math.PI*2);x.fillStyle=t1;x.fill();}}}
    }
    function grid(x,l,t,w,h,maxA,col,spd){x.font='500 8.5px Inter,system-ui,sans-serif';x.fillStyle=col;x.strokeStyle=col;x.textAlign='right';
      const step=spd?(maxA>400?100:50):maxA>20000?10000:maxA>8000?5000:2000;for(let a=0;a<=maxA;a+=step){const y=t+h-a/maxA*h;x.globalAlpha=a?.12:.3;x.beginPath();x.moveTo(l,y+.5);x.lineTo(l+w,y+.5);x.stroke();x.globalAlpha=.75;
        x.fillText(spd?String(a):a?(a>=18000?'FL'+a/100:a/1000+'k'):'0',l-6,y+3);}x.globalAlpha=1;}

    // === replay ===
    function syncReplay(){const can=recorded.length>2&&!world;$('p3play').disabled=!can;$('p3play').innerHTML=replay.playing?ICON.pause:ICON.play;$('p3rspd').textContent='×'+replay.speed;
      $('p3rinfo').textContent=replay.on?utc(replay.t):'';$('p3rspd').style.display=replay.on?'':'none';}
    function toggleReplay(){if(recorded.length<3)return;if(!replay.on){replay.on=true;replay.t=recorded[0].t;replay.playing=true;if(mode==='overview'||mode==='free')setGoal('follow');toast('Replaying The Recorded Trail');}
      else if(replay.playing)replay.playing=false;else{if(replay.t>=recorded[recorded.length-1].t){replay.on=false;toast('Back To Live');}else replay.playing=true;}syncReplay();}
    $('p3play').onclick=toggleReplay;
    $('p3rspd').onclick=()=>{const sp=[10,30,60,120];replay.speed=sp[(sp.indexOf(replay.speed)+1)%sp.length];syncReplay();};

    // === HUD text ===
    const CARD=['N','NE','E','SE','S','SW','W','NW'];
    const online=t=>{if(!t)return '';const m=Math.max(0,Math.round((Date.now()-new Date(t))/60000));return m>=60?Math.floor(m/60)+'h '+m%60+'m':m+'m';};
    function updateText(){
      if(world||!snap){$('p3wstats').textContent=`${traffic.length.toLocaleString()} aircraft · ${airports.length.toLocaleString()} active airports`;return;}
      const p=snap.p,fp=p.flight_plan||{},st=currentState();
      $('p3cs').textContent=p.callsign;$('p3star').setAttribute('aria-pressed',String(!!(options.isWatched&&options.isWatched(p))));$('p3star').hidden=!options.watch;
      $('p3chips').innerHTML=`<span class="p3-chip net">${esc(p._network||'VATSIM')}</span>${fp.aircraft_short||fp.aircraft?`<span class="p3-chip">${esc((fp.aircraft_short||fp.aircraft).split('/')[0])}</span>`:''}`;
      $('p3who').innerHTML=`<span>${esc(p.name||'')}</span><span>${p.logon_time?'online '+online(p.logon_time):''}</span>`;
      $('p3dep').textContent=fp.departure||'-';$('p3arr').textContent=fp.arrival||'-';
      let pct=0,sub=['',''];
      if(dense&&profile&&profile.ac){const tot=dense.total,at=replay.on?alongTrack(st.u):null,fl=clamp(at?at.s:profile.ac[0],0,tot);pct=fl/tot*100;const rem=(tot-fl)/NM;
        const eta=st.gs>40&&!replay.on?Date.now()+rem/st.gs*3600000:null;sub=[`<b>${Math.round(fl/NM).toLocaleString()}</b> nm flown`,`<b>${Math.round(rem).toLocaleString()}</b> nm to go${eta?` · ETA <b>${utc(eta)}</b>`:''}`];}
      else if(routePending)sub=['Loading filed route…',''];else sub=[fp.route?'Route could not be resolved':'No flight plan filed',''];
      $('p3fill').style.width=pct+'%';$('p3plane').style.left=pct+'%';$('p3sub').innerHTML=`<span>${sub[0]}</span><span>${sub[1]}</span>`;
      const vs=replay.on?0:verticalSpeed();$('p3alt').textContent=fmtFt(st.alt);$('p3alt').style.color=cssRGB(altRGB(st.alt));
      $('p3vs').textContent=replay.on?'replay':Math.abs(vs)<150?'Level':(vs>0?'↑ ':'↓ ')+Math.abs(Math.round(vs/50)*50).toLocaleString()+' fpm';
      $('p3gs').textContent=Math.round(st.gs)+' kt';$('p3mach').textContent=Math.round(st.gs*1.15078)+' mph';
      const h=Math.round(st.hdg*DEG+360)%360;$('p3hdg').textContent=String(h).padStart(3,'0')+'°';$('p3card').textContent=CARD[Math.round(h/45)%8];
      $('p3sq').textContent=p.transponder||'-';$('p3type').textContent=fp.flight_rules==='V'?'VFR':fp.flight_rules==='I'?'IFR':(fp.flight_rules||'-');
      const s=$('p3status');s.className='p3-status'+(snap.missing?' off':!snap.healthy?' warn':'');
      const hist=recorded.length>1?' · trail since '+utc(recorded[0].t):'';
      $('p3statusTxt').textContent=(replay.on?'Replay '+utc(replay.t):snap.missing?'Flight left the live feed':!snap.healthy?'Feed delayed':'Live')+' · updated '+utc(snap.lastSeen)+hist;
      const B=boost();$('p3scaleOut').textContent='×'+(B<10?B.toFixed(1).replace('.0',''):Math.round(B));if(autoScale)$('p3scale').value=String(Math.log(B)/Math.log(60)*100);
      syncReplay();
    }
    function syncButtons(){const set=(id,v)=>$('p3'+id).setAttribute('aria-pressed',String(!!v));
      set('Follow',mode==='follow');set('Chase',mode==='chase');set('Cockpit',mode==='cockpit');set('Overview',mode==='overview');set('Top',mode==='top');
      set('Orbit',orbitOn);set('Curtain',curtainOn);set('Traffic',trafficOn);set('Labels',S.labels!=='off');set('Settings',!$('p3set').hidden);set('Help',!$('p3help').hidden);
      $('p3auto').setAttribute('aria-pressed',String(autoScale));
      host.style.setProperty('--p3lblA',S.lblA);
      host.querySelectorAll('[data-set]').forEach(el=>{const k=el.dataset.set;if(el.classList.contains('p3-seg'))el.querySelectorAll('button').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.v===S[k])));
        else if(el.type==='checkbox')el.checked=!!S[k];else if(el.type==='range')el.value=String(Math.round(S[k]*100));});}
    function toast(t){const e=$('p3toast');e.textContent=t;e.classList.add('on');clearTimeout(e._t);e._t=setTimeout(()=>e.classList.remove('on'),1600);}

    // === lifecycle ===
    function refresh(){
      if(!active)return;
      if(world&&worldLocked){dirtyGeom=true;updateText();start();return;}
      const prevKey=snap&&snap.key;snap=options.snapshot();
      if(!snap||!snap.p){if(world){dirtyGeom=true;return;}close();return;}
      if(world){world=false;host.classList.remove('world');}
      const fp=snap.p.flight_plan||{},key=[snap.key,fp.departure,fp.arrival,fp.route].join('|');
      if(key!==routeKey){routeKey=key;route=[];dense=null;plan=null;routePending=true;const token=++routeToken;
        Promise.resolve(options.route(snap.p)).then(r=>{if(token!==routeToken)return;route=(r||[]).filter(p=>Array.isArray(p.coords)&&p.coords.every(Number.isFinite));buildDense();routePending=false;dirtyGeom=true;updateText();
          if(mode==='overview')setGoal('overview');}).catch(()=>{if(token!==routeToken)return;routePending=false;updateText();});}
      dirtyGeom=true;if(prevKey!==snap.key){replay.on=false;if(mode!=='cockpit'&&mode!=='chase')setGoal('follow');}updateText();start();
    }
    function resize(){
      if(recSize){const pr=host.parentElement.getBoundingClientRect(),a=recSize.w/recSize.h;let bw=pr.width,bh=bw/a;if(bh>pr.height){bh=pr.height;bw=bh*a;}
        Object.assign(host.style,{left:Math.round((pr.width-bw)/2)+'px',top:Math.round((pr.height-bh)/2)+'px',width:Math.round(bw)+'px',height:Math.round(bh)+'px',right:'auto',bottom:'auto'});}
      const b=host.getBoundingClientRect();width=Math.max(1,b.width);height=Math.max(1,b.height);
      const budget=S.quality==='low'?2200000:S.quality==='high'?8000000:4600000,cap=S.quality==='low'?1:2;
      ratio=recSize?recSize.w/width:Math.min(window.devicePixelRatio||1,cap,Math.sqrt(budget/(width*height)));const w=recSize?recSize.w:Math.floor(width*ratio),h=recSize?recSize.h:Math.floor(height*ratio);
      if(canvas.width!==w||canvas.height!==h){canvas.width=w;canvas.height=h;}shiftCache=null;drawProfile();}
    function open(opts){
      opts=opts||{};priorFocus=document.activeElement;active=true;host.hidden=false;
      if(!glOk)initGL();
      world=!!opts.world;worldLocked=world;host.classList.toggle('world',world);if(innerWidth<=760)host.classList.add('profmin');resize();
      inertNodes=[...document.getElementById('content').children].filter(n=>n!==host&&!n.inert).concat([...document.querySelectorAll('#app > .header,#app > .footer')].filter(n=>!n.inert));inertNodes.forEach(n=>n.inert=true);
      const fade=$('p3fade');fade.classList.remove('go');cardEl.hidden=true;cardFor=null;replay.on=false;
      setMode('follow');routeKey='';snap=null;
      if(world){const c=opts.center||[30,-40];Object.assign(cam,{lat:c[0],lon:c[1],alt:0,dist:26000,yaw:0,pitch:80*RAD});Object.assign(goal,cam,{dist:15000,pitch:72*RAD});flying=1;orbitOn=!reduceMotion();mode='free';dirtyGeom=true;updateText();start();}
      else{orbitOn=false;refresh();
        if(snap){const st=currentState(),ll=toLL(st.u);Object.assign(cam,{lat:ll[0],lon:ll[1],alt:0,dist:9000,yaw:st.hdg-.5,pitch:70*RAD});Object.assign(goal,cam,{dist:260,pitch:36*RAD,yaw:st.hdg-.9});flying=1;}}
      syncButtons();host.querySelector(world?'.p3-world [data-close]':'#path3dClose').focus({preventScroll:true});
      requestAnimationFrame(()=>{ensureTextures();fade.classList.add('go');start();});
      const hint=$('p3hint');hint.style.opacity='1';clearTimeout(hint._t);hint._t=setTimeout(()=>hint.style.opacity='0',5200);
    }
    function close(){
      if(!active)return;active=false;stop();pointers.clear();host.hidden=true;tipEl.hidden=true;hoverS=null;cardEl.hidden=true;$('p3set').hidden=true;$('p3help').hidden=true;
      if(document.fullscreenElement===host&&document.exitFullscreen)document.exitFullscreen().catch(()=>{});
      inertNodes.forEach(n=>n.inert=false);inertNodes=[];options.close();
      if(priorFocus&&priorFocus.isConnected)priorFocus.focus({preventScroll:true});
    }
    function snapshot(){
      if(!glOk)return;render(performance.now());
      const c=document.createElement('canvas');c.width=canvas.width;c.height=canvas.height;const x=c.getContext('2d');x.drawImage(canvas,0,0);
      const p=snap&&!world?snap.p:null,fp=p?p.flight_plan||{}:{},title=p?`${p.callsign}  ${fp.departure||''}${fp.arrival?' → '+fp.arrival:''}  ${fmtFt(currentState().alt)}`:'Live Globe';
      let out=c;
      if(window.PSSBrand)out=window.PSSBrand(c,{title,sub:new Date().toISOString().slice(0,16).replace('T',' ')+' UTC',p});
      else{const s=c.width/width;x.scale(s,s);x.fillStyle='rgba(0,0,0,.45)';x.fillRect(14,height-50,340,36);x.fillStyle='#fff';x.font='600 13px Inter,system-ui,sans-serif';x.fillText(title,26,height-27);
        x.font='500 10px Inter,system-ui';x.fillStyle='rgba(255,255,255,.75)';x.fillText('@pushstartsims · maps.pushstartsims.com · '+new Date().toISOString().slice(0,16).replace('T',' ')+'Z',26,height-14);}
      out.toBlob(b=>{if(!b)return;const a=document.createElement('a');a.href=URL.createObjectURL(b);a.download=(p?p.callsign:'globe')+'-3d-'+Date.now()+'.png';document.body.appendChild(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),4000);toast('Snapshot Saved');},'image/png');
    }

    // === input ===
    const userMove=()=>{flying=0;};
    host.querySelectorAll('[data-close]').forEach(b=>b.onclick=close);
    $('p3star').onclick=()=>{if(!snap||!options.watch)return;const on=options.watch(snap.p);$('p3star').setAttribute('aria-pressed',String(on));toast(on?'Added to watchlist - you’ll get alerts':'Removed from watchlist');};
    $('p3Follow').onclick=()=>setGoal('follow');$('p3Chase').onclick=()=>setGoal('chase');$('p3Overview').onclick=()=>setGoal('overview');
    $('p3Cockpit').onclick=()=>{if(mode==='cockpit'){setMode('follow');setGoal('follow');}else{setGoal('cockpit');toast('Cockpit View · Drag To Look Around');}};
    $('p3Top').onclick=()=>{if(mode==='top'){goal.pitch=38*RAD;setMode(snap&&!world?'follow':'free');flying=1;syncButtons();}else setGoal('top');};
    $('p3Orbit').onclick=()=>{orbitOn=!orbitOn;syncButtons();};$('p3Curtain').onclick=()=>{curtainOn=!curtainOn;syncButtons();};
    $('p3Traffic').onclick=()=>{trafficOn=!trafficOn;syncButtons();};
    const cycleLabels=()=>{S.labels=LABEL_MODES[(LABEL_MODES.indexOf(S.labels)+1)%LABEL_MODES.length];saveS();syncButtons();toast(LABEL_NAMES[S.labels]);};
    $('p3Labels').onclick=cycleLabels;
    $('p3Settings').onclick=()=>{$('p3set').hidden=!$('p3set').hidden;$('p3help').hidden=true;syncButtons();};
    $('p3Help').onclick=()=>{$('p3help').hidden=!$('p3help').hidden;$('p3set').hidden=true;syncButtons();};$('p3helpX').onclick=()=>{$('p3help').hidden=true;syncButtons();};
    $('p3Snap').onclick=snapshot;
    $('p3Full').onclick=()=>{try{if(document.fullscreenElement)document.exitFullscreen();else host.requestFullscreen().catch(()=>toast('Full screen is blocked by this page'));}catch(e){toast('Full screen is not available here');}};
    if(!host.requestFullscreen)$('p3Full').style.display='none';
    host.querySelectorAll('[data-set]').forEach(el=>{const k=el.dataset.set;
      if(el.classList.contains('p3-seg'))el.querySelectorAll('button').forEach(b=>b.onclick=()=>{S[k]=b.dataset.v;saveS();syncButtons();if(k==='quality'){resize();TEX.theme=null;ensureTextures();}});
      else el.oninput=()=>{S[k]=el.type==='checkbox'?el.checked:(+el.value)/100;saveS();syncButtons();if(k==='airports'||k==='trails')dirtyGeom=true;};});
    $('p3miniIn').onclick=()=>{miniRange=Math.max(40,miniRange/1.6);};$('p3miniOut').onclick=()=>{miniRange=Math.min(2500,miniRange*1.6);};
    $('p3pmode').querySelectorAll('button').forEach(b=>b.onclick=()=>{profMode=b.dataset.v;$('p3pmode').querySelectorAll('button').forEach(x=>x.setAttribute('aria-pressed',String(x===b)));drawProfile();});
    $('p3scale').oninput=e=>{autoScale=false;manualBoost=Math.max(1,Math.round(Math.pow(60,+e.target.value/100)*10)/10);syncButtons();updateText();};
    $('p3auto').onclick=()=>{autoScale=!autoScale;if(!autoScale)manualBoost=boost();syncButtons();updateText();};
    $('p3min').onclick=()=>{host.classList.toggle('profmin');shiftCache=null;setTimeout(drawProfile,320);};
    // World-mode search
    $('p3wq').addEventListener('input',e=>{const q=e.target.value.trim().toUpperCase(),res=$('p3wres');if(q.length<2){res.innerHTML='';return;}
      const hits=traffic.filter(t=>t.p.callsign.toUpperCase().includes(q)||((t.p.flight_plan||{}).departure||'')===q||((t.p.flight_plan||{}).arrival||'')===q).slice(0,6);
      res.innerHTML=hits.map((t,i)=>{const fp=t.p.flight_plan||{};return `<button data-i="${i}">${esc(t.p.callsign)}<span>${esc(fp.departure||'-')} → ${esc(fp.arrival||'-')} · ${fmtFt(t.alt)}</span></button>`;}).join('')||'<p>No match in the live feed.</p>';
      res.querySelectorAll('button').forEach(b=>b.onclick=()=>selectTraffic(hits[+b.dataset.i].p));});
    canvas.addEventListener('contextmenu',e=>e.preventDefault());
    canvas.addEventListener('wheel',e=>{e.preventDefault();userMove();if(mode==='cockpit')return;goal.dist=clamp(goal.dist*Math.exp(clamp(e.deltaY,-200,200)*.0022),2,30000);cam.dist=Math.exp(lerp(Math.log(cam.dist),Math.log(goal.dist),.5));},{passive:false});
    canvas.addEventListener('pointerdown',e=>{canvas.focus({preventScroll:true});canvas.setPointerCapture(e.pointerId);pointers.set(e.pointerId,{x:e.clientX,y:e.clientY,x0:e.clientX,y0:e.clientY});
      panMode=e.button===2||e.shiftKey;interacting=true;userMove();tipEl.hidden=true;$('p3hint').style.opacity='0';$('p3set').hidden=true;syncButtons();
      if(pointers.size===2){const a=[...pointers.values()];pinch=Math.hypot(a[0].x-a[1].x,a[0].y-a[1].y);}});
    canvas.addEventListener('pointermove',e=>{
      if(pointers.has(e.pointerId)){const pr=pointers.get(e.pointerId),dx=e.clientX-pr.x,dy=e.clientY-pr.y;pr.x=e.clientX;pr.y=e.clientY;userMove();
        if(mode==='cockpit'){ck.yaw+=dx/width*Math.PI;ck.pitch=clamp(ck.pitch-dy/height*Math.PI*.6,-60*RAD,40*RAD);return;}
        if(pointers.size===2){const a=[...pointers.values()],d=Math.hypot(a[0].x-a[1].x,a[0].y-a[1].y);if(pinch>2){goal.dist=clamp(goal.dist*pinch/d,2,30000);cam.dist=goal.dist;}pinch=d;return;}
        if(panMode){const kmpp=cam.dist*Math.tan(FOV/2)*2/height,f=frame(unit(cam.lat,cam.lon));
          const h=add(mul(f.north,Math.cos(cam.yaw)),mul(f.east,Math.sin(cam.yaw))),r=add(mul(f.east,Math.cos(cam.yaw)),mul(f.north,-Math.sin(cam.yaw)));
          const ll=toLL(add(unit(cam.lat,cam.lon),add(mul(r,-dx*kmpp/R),mul(h,dy*kmpp/R/Math.max(.3,Math.sin(cam.pitch))))));cam.lat=goal.lat=ll[0];cam.lon=goal.lon=ll[1];setMode('free');syncButtons();}
        else{goal.yaw=cam.yaw=cam.yaw+dx/width*Math.PI*1.6;goal.pitch=cam.pitch=clamp(cam.pitch+dy/height*Math.PI*.8,4*RAD,89.5*RAD);}
        return;}
      hoverAt(e);});
    function release(e){const pr=pointers.get(e.pointerId);pointers.delete(e.pointerId);if(canvas.hasPointerCapture(e.pointerId))canvas.releasePointerCapture(e.pointerId);pinch=0;interacting=pointers.size>0;
      if(pr&&Math.hypot(e.clientX-pr.x0,e.clientY-pr.y0)<5){if(hoverTraffic){const b=host.getBoundingClientRect();showCard('t',hoverTraffic,{x:e.clientX-b.left,y:e.clientY-b.top});}else{cardEl.hidden=true;cardFor=null;}}}
    canvas.addEventListener('pointerup',release);canvas.addEventListener('pointercancel',release);canvas.addEventListener('pointerleave',()=>{tipEl.hidden=true;hoverTraffic=null;});
    canvas.addEventListener('dblclick',()=>{userMove();goal.dist=clamp(goal.dist*.5,2,30000);});
    function hoverAt(e){
      if(!view)return;const b=host.getBoundingClientRect(),mx=e.clientX-b.left,my=e.clientY-b.top;let best=null,bd=14;
      if(trafficOn)for(const t of traffic){const w=mul(t.u,R+t.alt*view.as+view.lift);const s=project(w);if(!s)continue;const d=Math.hypot(s.x-mx,s.y-my);if(d<bd&&!occluded(w)){bd=d;best={t,s};}}
      hoverTraffic=best?best.t:null;canvas.style.cursor=best?'pointer':'';
      if(best){const p=best.t.p,fp=p.flight_plan||{};tipEl.innerHTML=`<b>${esc(p.callsign)}</b> <small>${esc(fp.aircraft_short||'')}</small><br>${fmtFt(best.t.alt)} · ${Math.round(best.t.gs)} kt<br><small>${esc(fp.departure||'-')} → ${esc(fp.arrival||'-')} · click for details</small>`;
        tipEl.style.left=best.s.x+'px';tipEl.style.top=best.s.y+'px';tipEl.hidden=false;}else tipEl.hidden=true;}
    profCanvas.addEventListener('pointermove',e=>{if(!dense)return;const b=profCanvas.getBoundingClientRect(),f=clamp((e.clientX-b.left-38)/(b.width-48),0,1);hoverS=f*dense.total;
      const hp=profileAt(hoverS);drawProfile();if(hp){const hb=host.getBoundingClientRect();tipEl.innerHTML=`<b>${profMode==='spd'&&hp.gs!=null?Math.round(hp.gs)+' kt':fmtFt(hp.alt)}</b> · ${Math.round(hoverS/NM).toLocaleString()} nm<br><small>${hp.kind}${replay.on?' · click to jump the replay':''}</small>`;
        tipEl.style.left=(e.clientX-hb.left)+'px';tipEl.style.top=(b.top-hb.top)+'px';tipEl.hidden=false;}});
    profCanvas.addEventListener('pointerleave',()=>{hoverS=null;tipEl.hidden=true;drawProfile();});
    profCanvas.addEventListener('click',()=>{if(hoverS==null)return;
      if(replay.on){const rs=recorded.filter(p=>p.s!=null);let best=null,bd=1e18;for(const p of rs){const d=Math.abs(p.s-hoverS);if(d<bd){bd=d;best=p;}}if(best){replay.t=best.t;syncReplay();}return;}
      const hp=profileAt(hoverS);if(!hp)return;const ll=toLL(hp.u);setMode('free');goal.lat=ll[0];goal.lon=ll[1];goal.alt=hp.alt*FT*boost();goal.dist=Math.min(goal.dist,400);flying=1;syncButtons();});
    host.addEventListener('keydown',e=>{
      if(e.key==='Escape'){e.preventDefault();if(!$('p3help').hidden||!$('p3set').hidden||!cardEl.hidden){$('p3help').hidden=true;$('p3set').hidden=true;cardEl.hidden=true;syncButtons();return;}close();return;}
      if(e.key==='Tab'){const nodes=[...host.querySelectorAll('button,input,canvas')].filter(n=>!n.disabled&&n.offsetParent!==null),i=nodes.indexOf(document.activeElement);
        if(e.shiftKey&&i===0){e.preventDefault();nodes[nodes.length-1].focus();}else if(!e.shiftKey&&i===nodes.length-1){e.preventDefault();nodes[0].focus();}return;}
      if(e.target.tagName==='INPUT')return;const k=e.key.toLowerCase();
      if(k==='arrowleft'){if(mode==='cockpit')ck.yaw-=.12;else goal.yaw-=.12;}else if(k==='arrowright'){if(mode==='cockpit')ck.yaw+=.12;else goal.yaw+=.12;}
      else if(k==='arrowup'){if(mode==='cockpit')ck.pitch=clamp(ck.pitch+.06,-60*RAD,40*RAD);else goal.pitch=clamp(goal.pitch+.08,4*RAD,89.5*RAD);}
      else if(k==='arrowdown'){if(mode==='cockpit')ck.pitch=clamp(ck.pitch-.06,-60*RAD,40*RAD);else goal.pitch=clamp(goal.pitch-.08,4*RAD,89.5*RAD);}
      else if(k==='+'||k==='='){goal.dist=clamp(goal.dist/1.3,2,30000);}else if(k==='-'){goal.dist=clamp(goal.dist*1.3,2,30000);}
      else if(k==='f')setGoal('follow');else if(k==='c')setGoal('chase');else if(k==='v')$('p3Cockpit').click();else if(k==='o'||k==='home')setGoal('overview');else if(k==='t')$('p3Top').click();
      else if(k===' '&&e.target===canvas){orbitOn=!orbitOn;syncButtons();}else if(k==='l')cycleLabels();else if(k==='r')toggleReplay();else if(k==='s')$('p3Settings').click();else if(k==='p')snapshot();else if(k==='?'||k==='/')$('p3Help').click();else return;
      e.preventDefault();flying=1;});
    document.addEventListener('keydown',e=>{if(active&&e.key==='Escape'&&!host.contains(e.target)){e.preventDefault();close();}});
    const io=new IntersectionObserver(e=>{visible=e[0].isIntersecting;if(visible)start();else stop();});io.observe(host);
    const ro=new ResizeObserver(()=>{if(active)resize();});ro.observe(host);
    document.addEventListener('visibilitychange',()=>{if(document.hidden)stop();else start();});
    new MutationObserver(()=>{if(active&&glOk){ensureTextures();dirtyGeom=true;drawProfile();}}).observe(document.documentElement,{attributes:true,attributeFilter:['data-theme']});
    setInterval(()=>{if(active){updateText();if(replay.on)drawProfile();}},1000);
    syncButtons();
    // Recording: a fixed drawing size, camera cues, a timed replay and frame-by-frame drawing, driven by the page's share tools.
    const record={
      size(w,h){recSize=w&&h?{w:Math.round(w),h:Math.round(h)}:null;if(!recSize)['left','top','width','height','right','bottom'].forEach(k=>{host.style[k]='';});resize();},
      cue(c){c=c||{};if(c.mode)setGoal(c.mode);if('orbit' in c){orbitOn=!!c.orbit;syncButtons();}
        if(c.replay&&recorded.length>2){replay.on=true;replay.t=recorded[0].t;replay.playing=true;replay.speed=c.replay;syncReplay();}
        else if(c.replay===false&&replay.on){replay.on=false;replay.playing=false;syncReplay();}},
      drive(on){if(on&&!recSaved)recSaved={speed:replay.speed,orbit:orbitOn};else if(!on&&recSaved){replay.speed=recSaved.speed;orbitOn=recSaved.orbit;recSaved=null;syncButtons();syncReplay();}recDrive=!!on;lastT=0;},
      step(now){if(active)render(now);},
      info:()=>({ready:glOk&&texReady,replayable:recorded.length>2,span:recorded.length>1?recorded[recorded.length-1].t-recorded[0].t:0}),
      // Where the aircraft and its drawn path (flown trail, then the planned route) are on screen, in CSS pixels.
      ac:()=>recAc,
      path(){const out=[],add=pts=>{let f=[];for(const q of pts){const s=project(mul(q.u,R+(q.a!=null?q.a:q.alt)*view.as+view.lift));if(s)f.push(s.x,s.y);else{if(f.length>2)out.push(f);f=[];}}if(f.length>2)out.push(f);};add(recorded);recPlan.forEach(add);return out;},
      get labels(){return labelsEl;},
      get canvas(){return canvas;}
    };
    return {open,close,refresh,record,visibility:()=>{if(options.visible())start();else stop();}};
  };
})();
