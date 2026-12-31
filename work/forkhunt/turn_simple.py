"""AB,AC,BC,BD physical; DA,CD virtual.
f : AB before AC; g : BC before BD; CD lands in either x or y.
DA targets A's first cone p. D is forbidden in q and r.
The early C cone v requires the CD destination to be a member
or to have its own requirements met.
"""
from itertools import product

names = "pqrustvwxy"
families = ("pqr", "ust", "vw", "xy")
caps = (0,1,3,2)
layers = {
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
}
assert set(layers) == set(product(range(2), repeat=2))

def actual(f,g):
    miss = (1, 11 if f else 13, 15, 2, 6 if g else 10, 14,
            4, 12, 8, 9)
    need = (7, 5 if f else 3, 1, 14, 10 if g else 6, 2,
            4, 4, 8, 8)
    source = (1,1,1,2,2,2,4,4,8,8)
    targets = [()] * 10
    targets[6] = (8,9)
    targets[8] = (0,)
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
            if j==6:return bool((s>>8&3) or (k&8))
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
