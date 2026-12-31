"""One outer missing pair (A,D), direction D→A.
Letters p,q,r = A inputs before both sends / middle / last
        u,s,t = B inputs before both sends / middle / last
        v,w   = C inputs before / after C→D
        x,y   = D inputs before / after D→A.
f = A→B before A→C, g = B→C before B→D.
All caps and output bits are in A,B,C,D order.
An interior or boundary label in x reaches D and either lies in p
or reaches A,B,C. A D→A contact in p suffices for this.
A root after either A send is inaccessible to D, by A→B after B→D
and A→C after C→D (H=0) and the same-cone late-contact argument.
"""
from itertools import product
names = "pqrustvwxy"
caps = (0,1,3,2)
layers = {
    (0,0): (
        "r|qt|quw|psw|qsw|ptw|puvx|quvx|psvx|qsvx|ptvx|puwx|puvy|quvy|psvy|qsvy|ptvy|puwy",
        "q|ps|t|puv|pw|uw|sw|pux|pvx|uvx|svx|puy|pvy|uvy|svy",
        "p|u|s|v|w|x",
        "pu|us|pv|uv|sv|utw|vw|px|ux|sx|vx|wx|y",
    ),
    (0,1): (
        "r|qt|quw|ptw|pqsx|puvx|quvx|psvx|qsvx|ptvx|puwx|pswx|qswx|qsy|puvy|quvy|psvy|ptvy|puwy|pswy",
        "q|t|puv|psv|pw|uw|pux|psx|pvx|uvx|svx|swx|puy|sy|pvy|uvy",
        "p|u|v|w|x",
        "pu|s|pv|uv|utw|vw|px|ux|vx|wx|y",
    ),
    (1,0): (
        "r|qut|qw|psw|ptw|qvx|puvx|psvx|ptvx|puwx|qvy|puvy|psvy|ptvy|puwy",
        "pq|qu|ps|qs|t|puv|pw|uw|sw|pux|pvx|uvx|svx|puy|pvy|uvy|svy",
        "p|q|u|s|v|w|x",
        "pu|us|pv|qv|uv|sv|utw|vw|px|qx|ux|sx|vx|wx|y",
    ),
    (1,1): (
        "r|qut|qw|ptw|pqusx|qvx|puvx|psvx|ptvx|puwx|pswx|qusy|qvy|puvy|psvy|ptvy|puwy|pswy",
        "pq|qu|t|puv|psv|qsv|pw|uw|svw|pux|psx|qsx|pvx|uvx|svx|swx|puy|sy|pvy|uvy",
        "p|q|u|v|w|x",
        "pu|s|pv|qv|uv|utw|vw|px|qx|ux|vx|wx|y",
    ),
}

def actual(f,g):
    # For each region, forbidden senders and a sufficient test for
    # possible membership among direct parents or exterior labels.
    miss = (1, 11 if f else 13, 15, 2, 6 if g else 10, 14, 4, 12, 8, 9)
    need = (7, 5 if f else 3, 1, 14, 10 if g else 6, 2, 12, 4, 8, 8)
    source = (1,1,1,2,2,2,4,4,8,8)
    return miss,need,source

def layer_table(f,g):
    out=[0]*1024
    for i,formula in enumerate(layers[f,g]):
        for word in formula.split("|"):
            out[sum(1<<names.index(x) for x in word)] |= 1<<i
    for j in range(10):
        for s in range(1024):
            if s>>j&1:out[s]|=out[s^(1<<j)]
    return out

def verify():
    for f,g in product(range(2),repeat=2):
        miss,need,source=actual(f,g)
        out=layer_table(f,g)
        for s in range(1024):
            m=0
            for j in range(10):
                if s>>j&1:m|=miss[j]
                assert out[s]&~out[s|1<<j]==0
            for i in range(4):
                if out[s]>>i&1:assert caps[i]+m.bit_count()>=4
            for k in range(16):
                expanded=s
                parents=0
                for j in range(10):
                    if need[j]&~k:continue
                    if j==8 and not (s&1 or k&7==7):continue
                    expanded|=1<<j
                    if s>>j&1:parents|=source[j]
                assert parents.bit_count()<=out[s].bit_count()-(out[expanded]&~k).bit_count()
    print("Verified all 65536 pointwise tests and all 4096 masks.")

if __name__=="__main__":verify()

