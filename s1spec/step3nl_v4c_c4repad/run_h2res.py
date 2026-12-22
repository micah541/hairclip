"""runs the __main__ block of step3nl_v4c/h2res.py in the namespace of the IMPORTED module h2res (so that the c4shim post-import hook,
which patches the module, applies).  Same code, same order; only __name__ differs (STRIDE is then 1, as in the pinned run)."""
import ast, sys
sys.path.insert(0, '/home/claude/s1spec/step3nl')
import h2res as HR
src = open('/home/claude/s1spec/step3nl_v4c/h2res.py').read(); tree = ast.parse(src)
main = [n for n in tree.body if isinstance(n, ast.If) and isinstance(n.test, ast.Compare) and getattr(n.test.left, 'id', '') == '__name__']
assert len(main) == 1 and HR.STRIDE == 1
assert open(HR.__file__).read() == src
exec(compile(ast.Module(body=main[0].body, type_ignores=[]), 'h2res.__main__', 'exec'), HR.__dict__)
