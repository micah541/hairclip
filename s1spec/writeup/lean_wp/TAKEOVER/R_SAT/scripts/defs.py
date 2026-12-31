import re,sys
for f in sys.argv[1:]:
    print('=== '+f); s=open(f).read(); s=re.sub(r'/-.*?-/',' ',s,flags=re.S); s=re.sub(r'--[^\n]*','',s)
    for m in re.finditer(r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable |private )?(def|structure|abbrev|namespace|inductive|instance) .*?(?=^\S|\Z)',s,flags=re.S|re.M): print(re.sub(r'\n\s*\n','\n',m[0]).rstrip()[:6000])
