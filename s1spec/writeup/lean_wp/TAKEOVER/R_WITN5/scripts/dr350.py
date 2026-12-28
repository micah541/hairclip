s=open('/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_WITN5/scripts/tipg.py').read()
i=s.index("le('Dr',"); s=s[:i]+"(print('Dr room',c,(A_(Dr)/supP(rs-Xm,rI-XI,aA-mA,bA-mA,r)).str(8),flush=True) if c in (340,349,350,351,360,75) else None); "+s[i:]
s=s.replace('R_WITN5/out/tipg','R_WITN5/tmp/drrun'); exec(compile(s,'x','exec'))
