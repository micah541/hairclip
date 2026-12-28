"""proposed patches applied to a COPY of drive.py (scripts/drive_patched.py); each replacement must match exactly once"""
import sys
P='../P1X/scripts/drive.py'; s=open(P).read()
R=[("    while mh/G>.7: G*=2\n","    while mh/G>.35: G*=2\n"),
("            if Qg<64: Qg*=2\n            else: G*=2\n","            if G*Qg<1024 and G<32: G*=2     # the Taylor remainder over a group fails first (failures at sub-piece 0 and at the last one)\n            else: Qg*=2\n"),
]
i=s.index('def l2u('); l=s[i:s.index('\n',i)]
R.append((l,"def l2u(v,p): return ub((arb.pi()/2*sum(((arb(fin(c).abs_upper())*arb(n+1)**p)**2 for n,c in enumerate(v)),arb(0))).sqrt())"))
for a,b in R: assert s.count(a)==1,a; s=s.replace(a,b)
s=s.replace("sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))","sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')")
open('scripts/drive_patched.py','w').write(s); print(l)
