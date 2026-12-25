import pickle,math
O='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/'
for i in (-1,47,48,95):
    h,C=pickle.load(open(O+f'C_{i}.pkl','rb')); lg=lambda p:(math.log10(abs(p[0]))+p[1]*math.log10(2)) if p[0] else -999
    M=len(C[0]); print(i,'M',M,'deg',len(C)-1,'coefs (deg 0) at n=j M/10:',[round(max(lg(C[0][n]) for n in range(max(0,j*M//10-12),j*M//10)),1) for j in range(1,11)]); print('   max over n per degree',[round(max(lg(c) for c in r),0) for r in C[::6]],round(max(lg(c) for c in C[-1]),1), 'n^4 weighted top degree',round(max(lg(c)+4*math.log10(n+1) for n,c in enumerate(C[-1])),1))
