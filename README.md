# Pushstart Virtual Flights Map

A live map and 3D globe of every pilot and controller on the VATSIM and IVAO virtual flight networks. Designed to be clearer and friendlier than a typical flight tracker.

**Live:** https://maps.pushstartsims.com

## Highlights

- Live traffic from VATSIM and IVAO, with pre-filed flights and active ATC
- Live 3D globe with every flight, plus a 3D path view for any aircraft
- Flight routes, ATC coverage zones, runways with extended centerlines and approach sectors
- Weather layers: satellite cloud cover, winds aloft, SIGMETs and METARs
- Airport boards, network pulse statistics, traffic list, search and quick filters
- Follow a flight, measure distance and bearing, share a photo, video or link
- Day and night modes, full screen, works on desktop and phone
- Open data only. Sources and licenses are listed in `THIRD-PARTY-NOTICES.txt`.

## Run it

Serve this folder with any static web server and open `index.html`.

The live network and weather feeds need a small proxy for cross-origin requests. Set `CORS_PROXY` and `BATCH_URL` in `index.html` to your own proxy before deploying.

---

Created by Pawan K Jajoo
© 2026 Pushstart LLC. All rights reserved. Third-party data and libraries remain under their own licenses.
