"""A to B to C with AC and CD. D contacts Q and B contacts early D.
The two additional cuts compare contacts from A and contacts returning to P.
"""
names="pqrustvwxyjk"
layers={
    ("ac",0): ["r|qw|puw|psvw|ptvw|qvx|puvx|psvx|ptvx|pswx|ptwx|qvy|puvy|psvy|ptvy|pswy|ptwy|swj|twj|uvxj|svxj|tvxj|uwxj|uvyj|svyj|tvyj|uwyj","ps|qs|t|pqv|puv|quv|sw|pvw|uvw|pqx|pux|qux|pvx|uvx|svx|pwx|uwx|pqy|puy|quy|pvy|uvy|svy|pwy|uwy|qj|uj|sj|wj|vxj|vyj","p|q|u|s|v|w|x|j","pq|pu|qu|us|pv|qv|uv|sv|pw|uw|vw|px|qx|ux|sx|vx|wx|y|pj|utj|vj|xj"],
    ("ac",1): ["r|qw|puw|ptvw|qvx|puvx|psvx|ptvx|pswx|ptwx|qvy|puvy|psvy|ptvy|pswy|ptwy|swj|twj|uvxj|svxj|tvxj|uwxj|uvyj|svyj|tvyj|uwyj","ps|qs|t|pqv|puv|quv|sw|pvw|uvw|pqx|pux|qux|sx|pvx|uvx|pwx|uwx|pqy|puy|quy|pvy|uvy|svy|pwy|uwy|qj|uj|sj|wj|vxj|vyj","p|q|u|s|v|w|x|j","pq|pu|qu|us|pv|qv|uv|sv|pw|uw|vw|px|qx|ux|vx|wx|y|pj|utj|vj|xj"],
    ("ad",0): ["r|qw|puw|qvx|puvx|psvx|ptvx|pswx|ptwx|qvy|puvy|psvy|ptvy|pswy|ptwy|swj|twj|uvxj|svxj|tvxj|uwxj|uvyj|svyj|tvyj|uwyj","ps|qs|t|pqv|puv|quv|sw|pvw|uvw|pqx|pux|qux|pvx|uvx|svx|pwx|uwx|pqy|puy|quy|pvy|uvy|svy|pwy|uwy|qj|uj|sj|wj|vxj|vyj","p|q|u|s|v|w|x|j","pq|pu|qu|us|pv|qv|uv|sv|pw|uw|vw|px|qx|ux|sx|vx|wx|y|pj|utj|vj|xj"],
    ("ad",1): ["r|qw|puw|qvx|puvx|psvx|ptvx|pswx|ptwx|qvy|puvy|psvy|ptvy|pswy|ptwy|swj|twj|uvxj|svxj|tvxj|uwxj|uvyj|svyj|tvyj|uwyj","ps|qs|t|pqv|puv|quv|sw|pvw|uvw|pqx|pux|qux|sx|pvx|uvx|pwx|uwx|pqy|puy|quy|pvy|uvy|svy|pwy|uwy|qj|uj|sj|wj|vxj|vyj","p|q|u|s|v|w|x|j","pq|pu|qu|us|pv|qv|uv|sv|pw|uw|vw|px|qx|ux|vx|wx|y|pj|utj|vj|xj"],
    ("back",0): ["r|ptv|qtv|qw|puw|psw|ptw|qvx|puvx|psvx|pqvy|puvy|quvy|psvy|qsvy|pqvj|puvj|quvj|psvj|qsvj|ptk|pqxk|puxk|quxk|psxk|qsxk|qtxk|qyk|puyk|psyk|qjk|pujk|psjk","pq|pu|qu|ps|qs|t|pv|qv|uv|sv|pw|uw|sw|vw|px|qx|ux|sx|vx|wx|pj|uj|sj|vj|xj|pk|uk|sk|vk|xk","p|q|u|s|v|w|x|j|k","pqv|puv|quv|psv|qsv|pvw|uvw|svw|tvw|pqx|pux|qux|psx|qsx|ptx|qtx|pvx|uvx|svx|tvx|pwx|uwx|swx|twx|y|qj|puj|psj|ptj|pvj|uvj|svj|tvj|wj|qk|puk|psk|wk|pxk|uxk|sxk|txk|jk"],
    ("back",1): ["r|ptv|qtv|qw|puw|psw|ptw|qvx|puvx|psvx|pqvy|puvy|quvy|psvy|qsvy|pqvj|puvj|quvj|psvj|qsvj|ptk|pqxk|puxk|quxk|psxk|qsxk|qtxk|qyk|puyk|psyk|qjk|pujk|psjk","pq|pu|qu|ps|qs|t|pv|qv|uv|sv|pw|uw|sw|vw|px|qx|ux|sx|vx|wx|pj|uj|sj|vj|xj|pk|uk|sk|vk|xk","p|q|u|s|v|w|x|j|k","pqv|puv|quv|psv|qsv|pvw|uvw|svw|tvw|pqx|pux|qux|psx|qsx|ptx|qtx|pvx|uvx|svx|tvx|pwx|uwx|swx|twx|y|qj|puj|psj|ptj|pvj|uvj|svj|tvj|wj|qk|puk|psk|wk|pxk|uxk|sxk|txk|jk"],
}
def actual(mode,g):
    back=mode=="back"
    miss=(1,3,15,2,6 if g else 10,14,4,12,8,11,5 if mode=="ac" else 9,5 if back else 0)
    need=(7,5,1,6,2 if g else 6,2,12,4,8,8,8 if back else 7,12 if back else 0)
    source=(1,1,1,2,2,2,4,4,8,8,8 if back else 1,4 if back else 0)
    caps=(0,2,3,1) if back else (0,1,3,2)
    def can(j,s,k):
        if need[j]&~k:return False
        viaQ=(k&8) and ((s&2) or k&5==5)
        if j==3 or (j==4 and g):return (s&256) or (back and (s&1024)) or viaQ
        if j==0 and mode=="ac":return (s&64) or k&12==12
        if j==0 and mode=="ad":return (s&256) or k&8
        if j==6 and back:return (s&1) or k&7==7
        if j==8:return viaQ and (not back or (s&1) or k&7==7)
        if j==10 and back:return viaQ
        return True
    return miss,need,source,caps,can

def verify():
    for key in layers:
        mode,h=key
        miss,need,source,caps,can=actual(mode,h)
        n=12 if mode=="back" else 11
        N=1<<n
        out=[0]*N
        for i,formula in enumerate(layers[key]):
            for word in formula.split("|"):
                out[sum(1<<names.index(x) for x in word)] |= 1<<i
        for j in range(n):
            for s in range(N):
                if s>>j&1:out[s]|=out[s^(1<<j)]
        for s in range(N):
            m=0
            for j in range(n):
                if s>>j&1:m|=miss[j]
            for i in range(4):
                if out[s]>>i&1:assert caps[i]+m.bit_count()>=4
            for k in range(16):
                expanded=s
                parents=0
                for j in range(n):
                    if not can(j,s,k):continue
                    expanded|=1<<j
                    if s>>j&1:parents|=source[j]
                assert parents.bit_count()<=out[s].bit_count()-(out[expanded]&~k).bit_count()
        print("Verified",key,N*16,"pointwise tests")
if __name__=="__main__":verify()
