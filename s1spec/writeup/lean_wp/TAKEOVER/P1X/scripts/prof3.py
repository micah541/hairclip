import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from core2 import *; from rate2 import *
import pickle,zlib,cProfile,pstats
R='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/r48/'
j=json.load(open(R+'s_00001.json')); pr,CI=pickle.loads(zlib.decompress(open(R+'s_00001.pkl.z','rb').read())); setprec(pr); C=toarb(CI,pr); h=int(j['h'][0])*2.**j['h'][1]
print('h',h,j['Q'],j['mu'][0],j['mu'][-1]); p=cProfile.Profile(); p.enable(); r=rateall(C,h,2,32); p.disable(); pstats.Stats(p).sort_stats('tottime').print_stats(16)
