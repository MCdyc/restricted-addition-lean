"""AB,AD,BC,CD physical. AC,DB virtual.
order records the three sends from A.
DB targets s. AC targets v when z is true, w otherwise.
The input bits follow names. Output masks and caps use A,B,C,D.
"""
from itertools import product, permutations

names = "pqrustvwxy"
families = ("pqru", "st", "vw", "xy")
caps = (0,1,3,2)
layers = {
    ("BCD",0): (
        "u|prx|qrx|rsx|rvx|psvx|qsvx|ptvx|qtvx|rwx|pswx|qswx|ptwx|qtwx|ry|pvy|qvy|pwy|qwy",
        "prs|qrs|t|psv|qsv|rsv|sw|psx|qsx|pvx|qvx|svx|pwx|qwx|psy|qsy|svy|pxy|qxy|vxy|wxy",
        "p|q|s|v|w|x",
        "r|ps|qs|pv|qv|sv|pw|qw|vw|px|qx|sx|vx|wx|y",
    ),
    ("BCD",1): (
        "u|prx|qrx|rsx|rvx|psvx|qsvx|ptvx|qtvx|rwx|pswx|qswx|ptwx|qtwx|ry|pvy|qvy|pwy|qwy",
        "prs|qrs|t|psv|qsv|rsv|sw|psx|qsx|pvx|qvx|svx|pwx|qwx|psy|qsy|svy|pxy|qxy|vxy|wxy",
        "p|q|s|v|w|x",
        "r|ps|qs|pv|qv|sv|pw|qw|vw|px|qx|sx|vx|wx|y",
    ),
    ("BDC",0): (
        "u|rw|rvx|psvx|qsvx|ptvx|qtvx|pswx|qswx|ptwx|qtwx|pvy|qvy|rvy|pwy|qwy",
        "rs|t|psv|qsv|sw|prx|qrx|psx|qsx|pvx|qvx|svx|pwx|qwx|psy|qsy|svy|pxy|qxy|rxy|vxy|wxy",
        "p|q|r|s|v|w|x",
        "pr|qr|ps|qs|pv|qv|rv|sv|pw|qw|vw|px|qx|rx|sx|vx|wx|y",
    ),
    ("BDC",1): (
        "u|rv|psvx|qsvx|ptvx|qtvx|rwx|pswx|qswx|ptwx|qtwx|pvy|qvy|pwy|qwy|rwy",
        "t|psv|qsv|sw|prx|qrx|psx|qsx|rsx|pvx|qvx|svx|pwx|qwx|psy|qsy|rsy|svy|pxy|qxy|rxy|vxy|wxy",
        "p|q|r|s|v|w|x",
        "ps|qs|rs|pv|qv|sv|pw|qw|rw|vw|px|qx|rx|sx|vx|wx|y",
    ),
    ("CBD",0): (
        "u|qsx|rsx|psvx|ptvx|qtvx|rtvx|pswx|ptwx|qtwx|rtwx|qy|ry|pvy|pwy",
        "pqs|prs|t|psv|qsv|rsv|sw|pqx|prx|psx|pvx|qvx|rvx|svx|pwx|qwx|rwx|psy|svy|pxy|vxy|wxy",
        "p|s|v|w|x",
        "q|r|ps|pv|sv|pw|vw|px|sx|vx|wx|y",
    ),
    ("CBD",1): (
        "u|qsx|rsx|psvx|ptvx|qtvx|rtvx|pswx|ptwx|qtwx|rtwx|qy|ry|pvy|pwy",
        "pqs|prs|t|psv|qsv|rsv|sw|pqx|prx|psx|pvx|qvx|rvx|svx|pwx|qwx|rwx|psy|svy|pxy|vxy|wxy",
        "p|s|v|w|x",
        "q|r|ps|pv|sv|pw|vw|px|sx|vx|wx|y",
    ),
    ("CDB",0): (
        "u|rt|rsw|qstx|psvx|qsvx|rsvx|ptvx|qtvx|pswx|qswx|ptwx|qtwx|qty|psvy|qsvy|rsvy|ptvy|pswy|qswy|ptwy",
        "r|t|psv|qsv|pw|sw|psx|qsx|pvx|qvx|svx|qwx|qy|psy|pvy|svy",
        "p|s|v|w|x",
        "q|ps|pv|sv|prw|ptw|vw|px|sx|vx|wx|y",
    ),
    ("CDB",1): (
        "u|rt|rsw|qstx|psvx|qsvx|rsvx|ptvx|qtvx|pswx|qswx|ptwx|qtwx|qty|psvy|qsvy|rsvy|ptvy|pswy|qswy|ptwy",
        "r|t|psv|qsv|pw|sw|psx|qsx|pvx|qvx|svx|qwx|qy|psy|pvy|svy",
        "p|s|v|w|x",
        "q|ps|pv|sv|prw|ptw|vw|px|sx|vx|wx|y",
    ),
    ("DBC",0): (
        "u|prt|rw|qsw|qtw|rvx|psvx|qsvx|ptvx|qtvx|pswx|ptwx|rvy|psvy|qsvy|ptvy|qtvy|pswy|ptwy",
        "pr|qr|qs|rs|t|psv|pw|qw|sw|psx|pvx|qvx|svx|psy|pvy|qvy|svy",
        "p|q|r|s|v|w|x",
        "pq|ps|pv|qv|rv|sv|ptw|vw|px|qx|rx|sx|vx|wx|y",
    ),
    ("DBC",1): (
        "u|rv|qtv|qsvw|psvx|qsvx|ptvx|rwx|pswx|qswx|ptwx|qtwx|psvy|qsvy|ptvy|rwy|pswy|qswy|ptwy|qtwy",
        "qr|t|qv|psv|pw|qw|sw|prx|psx|qsx|rsx|pvx|svx|pry|psy|qsy|rsy|pvy|svy",
        "p|q|r|s|v|w|x",
        "pr|ps|qs|rs|pv|sv|rw|ptw|qtw|vw|px|qx|rx|sx|vx|wx|y",
    ),
    ("DCB",0): (
        "u|rt|qtv|qsw|rsw|qtw|psvx|qsvx|rsvx|ptvx|pswx|ptwx|psvy|qsvy|rsvy|ptvy|pswy|ptwy",
        "r|qs|t|qv|psv|pw|qw|sw|psx|pvx|svx|psy|pvy|svy",
        "p|q|s|v|w|x",
        "pq|ps|pv|sv|prw|ptw|vw|px|qx|sx|vx|wx|y",
    ),
    ("DCB",1): (
        "u|rt|qtv|qsw|rsw|qtw|psvx|qsvx|rsvx|ptvx|pswx|ptwx|psvy|qsvy|rsvy|ptvy|pswy|ptwy",
        "r|qs|t|qv|psv|pw|qw|sw|psx|pvx|svx|psy|pvy|svy",
        "p|q|s|v|w|x",
        "pq|ps|pv|sv|prw|ptw|vw|px|qx|sx|vx|wx|y",
    ),
}
assert set(layers) == {(''.join(k),z) for k in permutations('BCD') for z in range(2)}

def actual(order,z):
    def mask(word):
        return 1 + sum(1<<"ABCD".index(c) for c in word)
    miss = tuple(mask(order[:i]) for i in range(4)) + (2,14,4,12,8,10)
    need = tuple(mask(order[i:])&~4 for i in range(4)) + (6,2,12,4,8,8)
    source = (1,1,1,1,2,2,4,4,8,8)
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
        order,z=key
        def can(j,s,k):
            if need[j]&~k:return False
            if j<=order.index('C'):
                if z:return (s>>6&1) or k&12==12
                return (s>>7&1) or k&4
            if j==8:return (s>>4&1) or k&6==6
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
