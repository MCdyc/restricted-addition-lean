"""AB,AC,BC,BD physical; DA,CD virtual.
AC before AB, g : BC before BD.
DA targets A's middle cone q; CD targets D's early cone x.
D's late cone y forbids A and C along with D.
The early C cone v requires x membership or the x requirements.
"""
from itertools import product

names = "pqrustvwxy"
families = ("pqr", "ust", "vw", "xy")
caps = (0,3,2,1)
layers = {
    (0,): (
        "r|qt|psv|qsv|ptv|puw|quw|psw|qsw|ptw|puvx|quvx|puvy|quvy",
        "p|q|u|s|t|v|x",
        "pq|pu|qu|ps|qs|pt|ut|st|pv|qv|uv|sv|tv|w|px|ux|sx|vx",
        "puv|quv|utv|usvw|qx|pux|psx|tx|pvx|uvx|svx|pwx|uwx|swx|y",
    ),
    (1,): (
        "r|qt|ptv|puw|quw|psw|ptw|qsx|puvx|quvx|psvx|qsy|puvy|quvy|psvy",
        "p|q|u|s|t|v|x",
        "pq|pu|qu|ps|us|pt|ut|pv|qv|uv|sv|tv|w|px|ux|vx",
        "qs|st|puv|quv|psv|utv|qx|pux|sx|tx|pvx|uvx|pwx|uwx|y",
    ),
}
assert set(layers) == set(product(range(2), repeat=1))

def actual(g):
    f,h = 0,1
    miss = (1, 11 if f else 5, 15, 2, 6 if g else 10, 14,
            4, 12, 8, 13)
    need = (7, 5 if f else 3, 1, 14, 10 if g else 6, 2,
            4, 4, 8, 8)
    source = (1,1,1,2,2,2,4,4,8,8)
    targets = [()] * 10
    targets[6] = (8,) if h else (9,)
    targets[8] = (1,)
    return miss,need,source,targets

def layer_table(key):
    out=[0]*1024
    for i,formula in enumerate(layers[key]):
        for word in formula.split("|"):
            out[sum(1<<names.index(x) for x in word)] |= 1<<i
    for j in range(10):
        for s in range(1024):
            if s>>j&1:out[s]|=out[s^(1<<j)]
    return out

def verify():
    assert "".join(families)==names
    print("families", list(families), "names", list(names), "caps", list(caps))
    for key in layers:
        miss,need,source,targets=actual(*key)
        print("case",key, "source",list(source))
        print("miss",list(miss), "need",list(need))
        print("virtual", {names[j]:[names[z] for z in ts] for j,ts in enumerate(targets) if ts})
        def can(j,s,k):
            if need[j]&~k:return False
            return all(s>>z&1 or can(z,s,k) for z in targets[j])
        for letter,formula in zip("ABCD",layers[key]):
            print(letter,formula)
        out=layer_table(key)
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
                    if not can(j,s,k):continue
                    expanded|=1<<j
                    if s>>j&1:parents|=source[j]
                assert parents.bit_count()<=out[s].bit_count()-(out[expanded]&~k).bit_count()
    print("Verified",len(layers)*16384,"pointwise tests and",len(layers)*1024,"masks.")

if __name__=="__main__":verify()
