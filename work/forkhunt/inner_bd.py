"""AB,AD,BC,CD physical. CA,BD virtual.
f indicates AB before AD, g indicates BC before BD, h indicates CA before CD.
BD targets y. CA targets p when f or z, q otherwise.
The input bits follow names. Output masks and caps use A,B,C,D.
"""
from itertools import product, permutations

names = "pqrustvwxy"
families = ("pqr", "ust", "vwx", "y")
caps = (0,2,1,3)
layers = {
    (0,0,0,0): (
        "r|qt|put|ptv|qsw|qsx|pusx|psvx|pty|puvy|quvy|psvy|qsvy|puwy|quwy|pswy|puxy|quxy|psxy",
        "q|pu|s|t|pv|uv|w|py|uy|vy",
        "qs|pus|st|puv|quv|psv|utv|qw|puw|sw|tw|pvw|x|puy|quy|psy|uty|pvy|qvy|uvy|svy|tvy|pwy|uwy",
        "p|u|v|y",
    ),
    (0,0,0,1): (
        "r|qt|put|ptv|pqsw|pusw|psvw|qsx|pusx|psvx|pty|puvy|quvy|psvy|qsvy|puwy|quwy|pswy|qswy|puxy|quxy|psxy",
        "q|pu|s|t|pv|uv|uw|py|uy|vy|wy",
        "qs|pus|st|puv|quv|psv|utv|pw|quw|utw|x|puy|quy|psy|uty|pvy|qvy|uvy|svy|tvy|qwy|uwy|swy|twy",
        "p|u|v|w|y",
    ),
    (0,0,1,0): (
        "r|qt|put|ptv|ptw|qsx|pusx|psvx|pswx|pty|puvy|quvy|psvy|qsvy|puwy|quwy|pswy|qswy|puxy|quxy|psxy",
        "q|pu|s|t|pv|uv|pw|uw|vw|py|uy|vy",
        "qs|pus|st|puv|quv|psv|utv|puw|quw|psw|utw|x|puy|quy|psy|uty|pvy|qvy|uvy|svy|tvy|wy",
        "p|u|v|w|y",
    ),
    (0,0,1,1): (
        "r|qt|put|ptv|ptw|qsx|pusx|psvx|pswx|pty|puvy|quvy|psvy|qsvy|puwy|quwy|pswy|qswy|puxy|quxy|psxy",
        "q|pu|s|t|pv|uv|pw|uw|vw|py|uy|vy",
        "qs|pus|st|puv|quv|psv|utv|puw|quw|psw|utw|x|puy|quy|psy|uty|pvy|qvy|uvy|svy|tvy|wy",
        "p|u|v|w|y",
    ),
    (0,1,0,0): (
        "r|qt|put|ptv|psy|qsy|pty|puvy|quvy|puwy|quwy|puxy|quxy",
        "q|pu|s|t|pv|uv|w|py|uy|vy",
        "pus|qus|ust|puv|quv|psv|qsv|utv|stv|qw|puw|psw|tw|pvw|x|puy|quy|usy|uty|pvy|qvy|uvy|svy|tvy|pwy|uwy|swy",
        "p|u|qs|st|v|sw|y",
    ),
    (0,1,0,1): (
        "r|qt|put|ptv|psy|qsy|pty|puvy|quvy|puwy|quwy|puxy|quxy",
        "q|pu|s|t|pv|uv|uw|py|uy|vy|wy",
        "pus|qus|ust|puv|quv|psv|qsv|utv|stv|pw|quw|qsw|utw|stw|x|puy|quy|usy|uty|pvy|qvy|uvy|svy|tvy|qwy|uwy|swy|twy",
        "p|u|qs|st|v|w|y",
    ),
    (0,1,1,0): (
        "r|qt|put|ptv|ptw|psy|qsy|pty|puvy|quvy|puwy|quwy|puxy|quxy",
        "q|pu|s|t|pv|uv|pw|uw|vw|py|uy|vy",
        "pus|qus|ust|puv|quv|psv|qsv|utv|stv|puw|quw|psw|qsw|utw|stw|x|puy|quy|usy|uty|pvy|qvy|uvy|svy|tvy|wy",
        "p|u|qs|st|v|w|y",
    ),
    (0,1,1,1): (
        "r|qt|put|ptv|ptw|psy|qsy|pty|puvy|quvy|puwy|quwy|puxy|quxy",
        "q|pu|s|t|pv|uv|pw|uw|vw|py|uy|vy",
        "pus|qus|ust|puv|quv|psv|qsv|utv|stv|puw|quw|psw|qsw|utw|stw|x|puy|quy|usy|uty|pvy|qvy|uvy|svy|tvy|wy",
        "p|u|qs|st|v|w|y",
    ),
    (1,0,0,0): (
        "r|pqs|pqt|psv|qsv|ptv|qtv|qsw|qtw|qy|pty|puvy|puwy|pswy|puxy|psxy",
        "pq|pu|qu|s|t|pv|qv|uv|qw|uw|py|uy|vy|wy",
        "pqu|put|qut|st|pqv|puv|quv|pw|quw|x|puy|psy|uty|pvy|uvy|svy|tvy|uwy|swy|twy",
        "p|q|u|v|w|y",
    ),
    (1,0,0,1): (
        "r|pqs|pqt|psv|qsv|ptv|qtv|qsw|qtw|qy|pty|puvy|puwy|pswy|puxy|psxy",
        "pq|pu|qu|s|t|pv|qv|uv|qw|uw|py|uy|vy|wy",
        "pqu|put|qut|st|pqv|puv|quv|pw|quw|x|puy|psy|uty|pvy|uvy|svy|tvy|uwy|swy|twy",
        "p|q|u|v|w|y",
    ),
    (1,0,1,0): (
        "r|pqs|pqt|psv|qsv|ptv|qtv|psw|ptw|qy|pty|puvy|puwy|puxy|psxy",
        "pq|pu|qu|s|t|pv|qv|uv|pw|uw|vw|py|uy|vy",
        "pqu|put|qut|st|pqv|puv|quv|qw|puw|x|puy|psy|uty|pvy|uvy|svy|tvy|wy",
        "p|q|u|v|w|y",
    ),
    (1,0,1,1): (
        "r|pqs|pqt|psv|qsv|ptv|qtv|psw|ptw|qy|pty|puvy|puwy|puxy|psxy",
        "pq|pu|qu|s|t|pv|qv|uv|pw|uw|vw|py|uy|vy",
        "pqu|put|qut|st|pqv|puv|quv|qw|puw|x|puy|psy|uty|pvy|uvy|svy|tvy|wy",
        "p|q|u|v|w|y",
    ),
    (1,1,0,0): (
        "r|put|qut|ptv|qtv|qvw|pqvx|qy|psy|pty|puvy|puwy|puxy",
        "pq|pu|qu|s|t|pv|qv|uv|qw|uw|py|uy|vy|wy",
        "pqu|pus|qus|pqv|puv|quv|psv|qsv|pw|quw|qsw|qtw|x|puy|usy|uty|pvy|uvy|svy|tvy|uwy|swy|twy",
        "p|q|u|v|w|y",
    ),
    (1,1,0,1): (
        "r|put|qut|ptv|qtv|qvw|pqvx|qy|psy|pty|puvy|puwy|puxy",
        "pq|pu|qu|s|t|pv|qv|uv|qw|uw|py|uy|vy|wy",
        "pqu|pus|qus|pqv|puv|quv|psv|qsv|pw|quw|qsw|qtw|x|puy|usy|uty|pvy|uvy|svy|tvy|uwy|swy|twy",
        "p|q|u|v|w|y",
    ),
    (1,1,1,0): (
        "r|put|qut|ptv|qtv|ptw|qy|psy|pty|puvy|puwy|puxy",
        "pq|pu|qu|s|t|pv|qv|uv|pw|uw|vw|py|uy|vy",
        "pqu|pus|qus|pqv|puv|quv|psv|qsv|qw|puw|psw|x|puy|usy|uty|pvy|uvy|svy|tvy|wy",
        "p|q|u|v|w|y",
    ),
    (1,1,1,1): (
        "r|put|qut|ptv|qtv|ptw|qy|psy|pty|puvy|puwy|puxy",
        "pq|pu|qu|s|t|pv|qv|uv|pw|uw|vw|py|uy|vy",
        "pqu|pus|qus|pqv|puv|quv|psv|qsv|qw|puw|psw|x|puy|usy|uty|pvy|uvy|svy|tvy|wy",
        "p|q|u|v|w|y",
    ),
}
assert set(layers) == set(product(range(2), repeat=4))

def actual(f,g,h,z):
    miss = (1, 7 if f else 9, 15, 2, 6 if g else 10, 14, 4, 5 if h else 12, 13, 8)
    need = (11, 9 if f else 3, 1, 6, 2 if g else 6, 2, 12, 12 if h else 4, 4, 8)
    source = (1,1,1,2,2,2,4,4,4,8)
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
        f,g,h,z=key
        def can(j,s,k):
            if need[j]&~k:return False
            if j==6 or (j==7 and not h):
                if f or z:return (s&1) or k&11==11
                return (s>>1&1) or k&3==3
            if j==3 or (j==4 and g):return (s>>9&1) or k&8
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
