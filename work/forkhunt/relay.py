"""AB,AC,BC,BD physical; DA,DC virtual.
f : AB before AC; g : BC before BD; h : DA before DC.
DA targets A's first cone p when f or z; otherwise A's middle cone q.
DC targets C's full cone v. Each earlier D zone requires every
later destination to be a member or to have its new labels known.
"""
from itertools import product

names = "pqrustvwxy"
families = ("pqr", "ust", "v", "wxy")
caps = (0,2,3,1)
layers = {
    (0,0,0,0): (
        "r|qt|put|psv|qsv|ptv|ptw|puvw|quvw|puvx|quvx|puvy|quvy",
        "q|pu|s|t|pv|uv|pw|uw|vw|x",
        "p|u|qs|st|v|w|sx",
        "pus|qus|ust|puv|quv|usv|utv|puw|quw|psw|qsw|utw|stw|pvw|qvw|uvw|svw|tvw|qx|pux|psx|tx|pvx|uvx|svx|pwx|y",
    ),
    (0,0,0,1): (
        "r|qt|put|psv|qsv|ptv|ptw|puvw|quvw|puvx|quvx|puvy|quvy",
        "q|pu|s|t|pv|uv|pw|uw|vw|ux|vx",
        "p|u|qs|st|v|w|x",
        "pus|qus|ust|puv|quv|usv|utv|puw|quw|psw|qsw|utw|stw|pvw|qvw|uvw|svw|tvw|px|qux|qsx|utx|stx|qvx|uvx|svx|tvx|y",
    ),
    (0,0,1,0): (
        "r|qt|put|psv|qsv|ptv|ptw|puvw|quvw|ptx|puvx|quvx|puvy|quvy",
        "q|pu|s|t|pv|uv|pw|uw|vw|px|ux|wx",
        "p|u|qs|st|v|w|x",
        "pus|qus|ust|puv|quv|usv|utv|puw|quw|psw|qsw|utw|stw|pvw|qvw|uvw|svw|tvw|pux|qux|psx|qsx|utx|stx|vx|y",
    ),
    (0,0,1,1): (
        "r|qt|put|psv|qsv|ptv|ptw|puvw|quvw|ptx|puvx|quvx|puvy|quvy",
        "q|pu|s|t|pv|uv|pw|uw|vw|px|ux|wx",
        "p|u|qs|st|v|w|x",
        "pus|qus|ust|puv|quv|usv|utv|puw|quw|psw|qsw|utw|stw|pvw|qvw|uvw|svw|tvw|pux|qux|psx|qsx|utx|stx|vx|y",
    ),
    (0,1,0,0): (
        "r|qt|put|ptv|ptw|puvw|quvw|psvw|qsvw|qsx|puvx|quvx|psvx|qsy|pusy|puvy|quvy|psvy|pswy",
        "q|pu|s|t|pv|uv|pw|uw|vw|x",
        "p|u|v|w",
        "qs|pus|st|puv|quv|psv|utv|puw|quw|psw|utw|pvw|qvw|uvw|svw|tvw|qx|pux|sx|tx|pvx|uvx|pwx|y",
    ),
    (0,1,0,1): (
        "r|qt|put|ptv|ptw|puvw|quvw|psvw|qsvw|pqsx|pusx|puvx|quvx|psvx|qsvx|pswx|qsy|pusy|puvy|quvy|psvy|pswy",
        "q|pu|s|t|pv|uv|pw|uw|vw|ux|vx",
        "p|u|v|w|x",
        "qs|pus|st|puv|quv|psv|utv|puw|quw|psw|utw|pvw|qvw|uvw|svw|tvw|px|qux|utx|qvx|uvx|svx|tvx|y",
    ),
    (0,1,1,0): (
        "r|qt|put|ptv|ptw|puvw|quvw|psvw|qsvw|ptx|puvx|quvx|psvx|qsvx|qsy|pusy|puvy|quvy|psvy|pswy|psxy",
        "q|pu|s|t|pv|uv|pw|uw|vw|px|ux|wx",
        "p|u|v|w|x",
        "qs|pus|st|puv|quv|psv|utv|puw|quw|psw|utw|pvw|qvw|uvw|svw|tvw|pux|qux|psx|utx|vx|y",
    ),
    (0,1,1,1): (
        "r|qt|put|ptv|ptw|puvw|quvw|psvw|qsvw|ptx|puvx|quvx|psvx|qsvx|qsy|pusy|puvy|quvy|psvy|pswy|psxy",
        "q|pu|s|t|pv|uv|pw|uw|vw|px|ux|wx",
        "p|u|v|w|x",
        "qs|pus|st|puv|quv|psv|utv|puw|quw|psw|utw|pvw|qvw|uvw|svw|tvw|pux|qux|psx|utx|vx|y",
    ),
    (1,0,0,0): (
        "r|put|qut|qv|psv|ptv|ptw|qtw|puvw|puvx|qwx|puvy|pqwy",
        "pq|pu|qu|s|t|pv|uv|pw|qw|uw|vw|qx|ux|vx",
        "p|q|u|v|w|x",
        "pqu|pus|qus|puv|usv|utv|pqw|puw|quw|psw|qsw|pvw|uvw|svw|tvw|px|qux|qsx|qtx|uvx|svx|tvx|y",
    ),
    (1,0,0,1): (
        "r|put|qut|qv|psv|ptv|ptw|qtw|puvw|puvx|qwx|puvy|pqwy",
        "pq|pu|qu|s|t|pv|uv|pw|qw|uw|vw|qx|ux|vx",
        "p|q|u|v|w|x",
        "pqu|pus|qus|puv|usv|utv|pqw|puw|quw|psw|qsw|pvw|uvw|svw|tvw|px|qux|qsx|qtx|uvx|svx|tvx|y",
    ),
    (1,0,1,0): (
        "r|put|qut|qv|psv|ptv|ptw|qtw|puvw|ptx|puvx|puvy",
        "pq|pu|qu|s|t|pv|uv|pw|qw|uw|vw|px|ux|wx",
        "p|q|u|v|w|x",
        "pqu|pus|qus|puv|usv|utv|pqw|puw|quw|psw|qsw|pvw|uvw|svw|tvw|qx|pux|psx|vx|y",
    ),
    (1,0,1,1): (
        "r|put|qut|qv|psv|ptv|ptw|qtw|puvw|ptx|puvx|puvy",
        "pq|pu|qu|s|t|pv|uv|pw|qw|uw|vw|px|ux|wx",
        "p|q|u|v|w|x",
        "pqu|pus|qus|puv|usv|utv|pqw|puw|quw|psw|qsw|pvw|uvw|svw|tvw|qx|pux|psx|vx|y",
    ),
    (1,1,0,0): (
        "r|pqs|pqt|qv|ptv|psw|qsw|ptw|qtw|puvw|qsx|qtx|puvx|psvx|puvy|psvy",
        "pq|pu|qu|s|t|pv|uv|pw|qw|uw|vw|qx|ux|vx",
        "p|q|u|v|w|x",
        "pqu|put|qut|st|puv|psv|utv|pqw|puw|quw|pvw|uvw|svw|tvw|px|qux|uvx|svx|tvx|y",
    ),
    (1,1,0,1): (
        "r|pqs|pqt|qv|ptv|psw|qsw|ptw|qtw|puvw|qsx|qtx|puvx|psvx|puvy|psvy",
        "pq|pu|qu|s|t|pv|uv|pw|qw|uw|vw|qx|ux|vx",
        "p|q|u|v|w|x",
        "pqu|put|qut|st|puv|psv|utv|pqw|puw|quw|pvw|uvw|svw|tvw|px|qux|uvx|svx|tvx|y",
    ),
    (1,1,1,0): (
        "r|pqs|pqt|qv|ptv|psw|qsw|ptw|qtw|puvw|psx|ptx|puvx|puvy|psvy",
        "pq|pu|qu|s|t|pv|uv|pw|qw|uw|vw|px|ux|wx",
        "p|q|u|v|w|x",
        "pqu|put|qut|st|puv|psv|utv|pqw|puw|quw|pvw|uvw|svw|tvw|qx|pux|vx|y",
    ),
    (1,1,1,1): (
        "r|pqs|pqt|qv|ptv|psw|qsw|ptw|qtw|puvw|psx|ptx|puvx|puvy|psvy",
        "pq|pu|qu|s|t|pv|uv|pw|qw|uw|vw|px|ux|wx",
        "p|q|u|v|w|x",
        "pqu|put|qut|st|puv|psv|utv|pqw|puw|quw|pvw|uvw|svw|tvw|qx|pux|vx|y",
    ),
}
assert set(layers) == set(product(range(2), repeat=4))

def actual(f,g,h,z):
    miss = (1, 11 if f else 5, 15, 2, 6 if g else 10, 14,
            4, 8, 9 if h else 12, 13)
    need = (7, 5 if f else 3, 1, 14, 10 if g else 6, 2,
            4, 8, 8, 8)
    source = (1,1,1,2,2,2,4,8,8,8)
    targets = [()] * 10
    to_a = 0 if f or z else 1
    targets[7] = (to_a,6)
    targets[8] = (6,) if h else (to_a,)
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
