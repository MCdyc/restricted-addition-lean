"""AB,AD,BC,CD physical. CA,DB virtual.
f indicates AB before AD and g indicates CA before CD.
DB targets u. CA targets p if f, and p or q otherwise.
The input bits follow names. Output masks and caps use A,B,C,D.
"""
from itertools import product, permutations

names = "pqrustvwxy"
families = ("pqr", "us", "tvw", "xy")
caps = (0,3,1,2)
layers = {
    (0,0): (
        "r|qs|quv|quw|psx|putx|qutx|puvx|puwx|psy|puty|quty|puvy|puwy",
        "p|q|u|s|t|v|x",
        "qu|us|qt|put|st|pv|qv|uv|sv|w|pux|ptx|utx|puy|pty|uty",
        "pq|pu|ps|pt|ut|tv|qtw|stw|px|qx|ux|sx|tx|vx|y",
    ),
    (0,1): (
        "r|qs|quw|psx|putx|qutx|puvx|quvx|puwx|psy|puty|quty|puvy|quvy|puwy",
        "p|q|u|s|t|x",
        "qu|us|qt|put|st|pqv|puv|psv|w|pux|ptx|utx|pvx|qvx|uvx|svx|puy|pty|uty|vy",
        "pq|pu|ps|pt|ut|v|qtw|stw|px|qx|ux|sx|tx|y",
    ),
    (1,0): (
        "r|qux|psx|qsx|putx|puvx|puwx|qy|psy|puty|puvy|puwy",
        "p|u|s|t|v|x",
        "pqu|us|pqt|put|qut|st|pv|uv|sv|w|pux|ptx|qtx|utx|qvx|puy|pty|uty|txy|vxy",
        "q|pu|ps|pt|ut|stw|px|ux|sx|tx|vx|y",
    ),
    (1,1): (
        "r|qux|psx|qsx|putx|puvx|puwx|qy|psy|puty|puvy|puwy",
        "p|u|s|t|x",
        "pqu|us|pqt|put|qut|st|qv|puv|psv|w|pux|ptx|qtx|utx|pvx|uvx|svx|puy|pty|uty|vy|txy",
        "q|pu|ps|pt|ut|v|stw|px|ux|sx|tx|y",
    ),
}
assert set(layers) == set(product(range(2), repeat=2))

def actual(f,g):
    miss = (1, 7 if f else 9, 15, 2, 14, 4, 5 if g else 12, 13, 8, 10)
    need = (11, 9 if f else 3, 1, 6, 2, 12, 12 if g else 4, 4, 8, 8)
    source = (1,1,1,2,2,4,4,4,8,8)
    return miss,need,source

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
        miss,need,source=actual(*key)
        print("case",key, "source",list(source))
        print("miss",list(miss), "need",list(need))
        f,g=key
        def can(j,s,k):
            if need[j]&~k:return False
            if j==5 or (j==6 and not g):
                if f:return (s&1) or k&11==11
                return (s&3) or k&3==3
            if j==8:return (s>>3&1) or k&6==6
            return True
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
