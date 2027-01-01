"""premises of finiteFI against finiteFK: fields of Cert1I/2I/3I and Cert2K/3K from the Lean text; conclusions compared token by token (comments removed)."""
import re,json,os,sys
T=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..')+'/'; sys.path.insert(0,T+'S1FINE/scripts'); from leanx import strip_comments
L=T+'../../../../lean/CWFlow/Hairclip/'; rd=lambda f:strip_comments(open(L+f,encoding='utf-8').read())
def st(t,n): c=t[re.search(r'^structure %s\b'%n,t,re.M).start():]; c=c[:re.search(r'\n\s*\n',c).start()]; return {a:re.sub(r'\s+',' ',b).strip() for a,b in re.findall(r'^  (\w+) :(.*?)(?=^  \w+ :|\Z)',c,re.M|re.S)}
def thm(t,n): m=t[t.index('theorem '+n):]; m=m[:m.index(':=\n')]; h,c=m.split(' :\n',1); return re.findall(r'\((\w+) : ([\w.]+)\)',h),c.split()
I,J,K,H=rd('Redux2/Main.lean'),rd('Redux3/Main.lean'),rd('Redux3/MainK.lean'),rd('P2W6/Combined.lean'); pi,ci=thm(I,'hairclip_blowup_finiteFI'); pj,cj=thm(J,'hairclip_blowup_finiteFJ'); pk,ck=thm(K,'hairclip_blowup_finiteFK'); ph,ch=thm(H,'hairclip_blowup_finiteFH')
print('premises FI',pi); print('premises FK',pk); assert pi[0]==pk[0] and pi[3:]==pk[3:] and ci==cj==ck==ch and len(ci)>50; print('conclusion token-identical FH = FI = FJ = FK,',len(ck),'tokens')
for a,b in (('Cert2I','Cert2K'),('Cert3I','Cert3K')):
    x,y=st(I,a),st(K,b); print(a,len(x),'->',b,len(y),'gone',[z for z in x if z not in y],'changed',[(z,x[z],y[z]) for z in x if z in y and x[z]!=y[z]],'new',[z for z in y if z not in x])
