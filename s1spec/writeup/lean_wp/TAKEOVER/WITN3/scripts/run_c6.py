"""Runs an UNCHANGED program P2CERT/scripts/<PROG> with the module c6base of WITN3 (S1FINE data) and the output directory WITN3/out.   usage: run_c6.py PROG args"""
import sys, os, runpy
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); import c6base; assert 'WITN3' in c6base.__file__; c6base.OUT = os.path.join(H, '..', 'out'); c6base.frameP.__globals__['OUT'] = c6base.OUT
P = os.path.join(H, '..', '..', 'P2CERT', 'scripts', sys.argv[1]); sys.argv = sys.argv[1:]; runpy.run_path(P, run_name='__main__')
