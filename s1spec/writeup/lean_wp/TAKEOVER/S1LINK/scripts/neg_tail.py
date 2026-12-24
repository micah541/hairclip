"""negative test: tail constant HH x 1000 (weaker fact). The box at X=49 must be wider than with the exported constant."""
import sys,os,runpy; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D); import s1facts; f0=s1facts.facts
def f():
    d=f0(); d['HH']*=1000; return d
s1facts.facts=f; sys.argv=[D+'/chain.py','weaktail']; runpy.run_path(D+'/chain.py',run_name='__main__')
