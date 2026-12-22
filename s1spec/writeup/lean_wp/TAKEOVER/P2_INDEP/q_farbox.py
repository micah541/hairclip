# e''' box for y<28: (1) [22,28] from F2,F3 (C4 with |I|=6); (2) sensitivity of N3' + camp to the box; label [num, from certified amp]
import json,math
A=json.load(open('/home/claude/s1spec/step4/p2/t8se/constants/amp_A1_w180.json'))['per_slab']
for Y in (1e-12,1.7e-12):
    m=0
    for i in range(len(A['2']['aF'])):
        s2,s3=[A[j]['aF'][i]*Y+A[j]['bF'][i] for j in('2','3')]
        w2=math.sqrt(s2**2/(28*22**2*6)+2*s2*s3/(28*22**3)); m=max(m,w2*30.2491**2)
    print('Y',Y,'sup x^2|e3| on y in [22,28] <=',m,'vs 1e-2')
