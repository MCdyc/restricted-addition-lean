names = "pqrustvwxy"
caps = (0,1,3,2)
layers = {
    (0,0,1): ["r|qt|quw|psw|qsw|ptw|puvx|quvx|psvx|qsvx|ptvx|puwx|puvy|quvy|psvy|qsvy|ptvy|puwy","q|ps|t|puv|pw|uw|sw|pux|pvx|uvx|svx|puy|pvy|uvy|svy","p|u|s|v|w|x","pu|us|pv|uv|sv|utw|vw|px|ux|sx|vx|wx|y"],
    (0,0,0): ["r|qt|quw|psw|qsw|ptw|puvx|quvx|psvx|qsvx|ptvx|puwx|puvy|quvy|psvy|qsvy|ptvy|puwy","q|ps|t|puv|pw|uw|sw|pux|pvx|uvx|svx|puy|pvy|uvy|svy","p|u|s|v|w|x","pu|us|pv|uv|sv|utw|vw|px|ux|sx|vx|wx|y"],
    (0,1,1): ["r|pqs|qt|quw|psw|qsw|ptw|qsx|puvx|quvx|psvx|ptvx|puwx|puvy|quvy|psvy|qsvy|ptvy|puwy","q|ps|t|puv|pw|uw|sw|pux|sx|pvx|uvx|puy|pvy|uvy|svy","p|u|s|v|w|x","pu|pv|uv|sv|utw|vw|px|ux|vx|wx|y"],
    (0,1,0): ["r|qt|quw|ptw|pqsx|puvx|quvx|psvx|qsvx|ptvx|puwx|pswx|qswx|qsy|puvy|quvy|psvy|ptvy|puwy|pswy","q|t|puv|psv|pw|uw|pux|psx|pvx|uvx|svx|swx|puy|sy|pvy|uvy","p|u|v|w|x","pu|s|pv|uv|utw|vw|px|ux|vx|wx|y"],
    (1,0,1): ["r|qut|qw|psw|ptw|qvx|puvx|psvx|ptvx|puwx|qvy|puvy|psvy|ptvy|puwy","pq|qu|ps|qs|t|puv|pw|uw|sw|pux|pvx|uvx|svx|puy|pvy|uvy|svy","p|q|u|s|v|w|x","pu|us|pv|qv|uv|sv|utw|vw|px|qx|ux|sx|vx|wx|y"],
    (1,0,0): ["r|qut|qw|psw|ptw|qvx|puvx|psvx|ptvx|puwx|qvy|puvy|psvy|ptvy|puwy","pq|qu|ps|qs|t|puv|pw|uw|sw|pux|pvx|uvx|svx|puy|pvy|uvy|svy","p|q|u|s|v|w|x","pu|us|pv|qv|uv|sv|utw|vw|px|qx|ux|sx|vx|wx|y"],
    (1,1,1): ["r|qut|qw|psw|ptw|qusx|qvx|puvx|psvx|ptvx|puwx|pqusy|qvy|puvy|psvy|ptvy|puwy","pq|qu|ps|qs|t|puv|pw|uw|sw|pux|sx|pvx|uvx|puy|pvy|uvy|svy","p|q|u|s|v|w|x","pu|pv|qv|uv|sv|utw|vw|px|qx|ux|vx|wx|y"],
    (1,1,0): ["r|qut|qw|ptw|pqusx|qvx|puvx|psvx|ptvx|puwx|pswx|qusy|qvy|puvy|psvy|ptvy|puwy|pswy","pq|qu|t|puv|psv|qsv|pw|uw|svw|pux|psx|qsx|pvx|uvx|svx|swx|puy|sy|pvy|uvy","p|q|u|v|w|x","pu|s|pv|qv|uv|utw|vw|px|qx|ux|vx|wx|y"],
}

def actual(f,g,z):
    miss=(1,11 if f else 13,15,2,6 if g else 10,14,4,12,8,9)
    need=(7,5 if f else 3,1,6,2 if g else 6,2,12,4,8,8)
    source=(1,1,1,2,2,2,4,4,8,8)
    def can(j,s,k):
        if need[j]&~k:return False
        viaA=(k&8) and ((s&1) or k&7==7)
        if j==3 or (j==4 and g):
            if z:return (s&256) or viaA
            return (s&512) or k&8
        if j==8:return viaA
        return True
    return miss,need,source,caps,can

def verify():
    for key in layers:
        miss,need,source,caps,can=actual(*key)
        n=10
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
