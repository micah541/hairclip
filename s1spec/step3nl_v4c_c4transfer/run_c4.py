"""runner: python3 -I -B run_c4.py <mode c3|c4> <args_json> <script> [script args...]   (cwd = run directory)
Activates c4shim in the given mode, runs the script as __main__, then writes an args block: argv, env, cwd, mode,
sha256 of every /home/claude module loaded, and of the output files given in env C4T_OUTPUTS (comma list, relative to cwd)."""
import sys, os, json, time, hashlib, runpy, platform
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
mode, argsjson, script = sys.argv[1], os.path.abspath(sys.argv[2]), os.path.abspath(sys.argv[3])
extra = [p for p in os.environ.get('C4T_PATH', '').split(':') if p]
sys.path[:0] = [HERE, os.path.dirname(script)] + extra
import c4shim
c4shim.activate(mode)
sys.argv = [script] + sys.argv[4:]
t0 = time.time()
runpy.run_path(script, run_name='__main__')
dt = time.time() - t0
shim_report = c4shim.report()
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
mods = {}
for name, m in list(sys.modules.items()):
    f = getattr(m, '__file__', None)
    if f and f.startswith('/home/claude/'): mods[name] = dict(path=f, sha256=sha(f))
outs = {o: sha(o) for o in os.environ.get('C4T_OUTPUTS', '').split(',') if o}
ins = {p: sha(p) for p in os.environ.get('C4T_INPUTS', '').split(',') if p}
import flint, sympy
json.dump(dict(argv=[sys.executable, '-I', '-B', os.path.abspath(__file__), mode, argsjson, script] + sys.argv[1:], cwd=os.getcwd(), mode=mode,
               env={k: os.environ.get(k) for k in ('C4T_PATH', 'C4T_OUTPUTS', 'C4T_INPUTS', 'V4BOUT', 'PYTHONHASHSEED')},
               python=platform.python_version(), flint=flint.__version__, sympy=sympy.__version__,
               shim=shim_report, modules=mods, data_inputs=ins, outputs=outs, runtime_s=dt), open(argsjson, 'w'), indent=1, sort_keys=True)
