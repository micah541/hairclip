import json,os
H=os.path.dirname(os.path.abspath(__file__)); c=json.load(open(H+'/../out/cert_trunc.json'))
p=H+'/../../../../../../lean/CWFlow/Hairclip/S1Ex/Sys.lean'; s=open(p).read()
s=s.replace('![YQ, 0]','!['+',\n  '.join('%d / 2 ^ 200'%x for x in c['Yq200'])+', 0]').replace('![ES]','!['+', '.join('%d / 2 ^ 150'%x for x in c['es'])+']')
open(p,'w',newline='\n').write(s)
