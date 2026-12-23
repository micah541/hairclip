import subprocess,sys
for s in [2,3,4,5,10,20,40,80,120,160,180]: subprocess.run([sys.executable,'-I','-B','tipjets.py',str(s),'4'])
