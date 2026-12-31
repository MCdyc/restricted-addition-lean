"""Missing BD with a virtual D→B. A,B,C,D have bit values 1,2,4,8.
Actual edges are AB,AC,AD,BC,CD. Regions named as follows.
p,q,r,u are A-cones in order about the three A-sends.
s,t are B-cones before / after BC.
v,w are C-cones before / after CD.
x,y are D-cones before / after the virtual DB.
The key is the order of A-sends, written as the three target letters.

CD must be before BC by H=0. Thus D cannot access the B-cone rooted
after BC. Any later D-contact would force C to have sent there, but C
is forbidden after BC. So the virtual contact always lands in s.
For D-early x it implies either membership in s or reaching B and C.
The six choices arise from the extra source A and its three actual
sends. The four layers use caps (0,1,3,2). The extra cap over actual
indegrees (0,1,2,2) goes to C, the intermediate vertex of B→C→D.
"""
from itertools import permutations
names = "pqrustvwxy"
families = ("pqru", "st", "vw", "xy")
caps = (0,1,3,2)
layers = {
    "BCD": (
        "u|prx|qrx|rsx|rvx|psvx|qsvx|ptvx|qtvx|rwx|pswx|qswx|ptwx|qtwx|ry|pvy|qvy|pwy|qwy",
        "prs|qrs|t|psv|qsv|rsv|sw|psx|qsx|pvx|qvx|svx|pwx|qwx|psy|qsy|svy|pxy|qxy|vxy|wxy",
        "p|q|s|v|w|x",
        "r|ps|qs|pv|qv|sv|pw|qw|vw|px|qx|sx|vx|wx|y",
    ),
    "BDC": (
        "u|rw|rvx|psvx|qsvx|ptvx|qtvx|pswx|qswx|ptwx|qtwx|pvy|qvy|rvy|pwy|qwy",
        "rs|t|psv|qsv|sw|prx|qrx|psx|qsx|pvx|qvx|svx|pwx|qwx|psy|qsy|svy|pxy|qxy|rxy|vxy|wxy",
        "p|q|r|s|v|w|x",
        "pr|qr|ps|qs|pv|qv|rv|sv|pw|qw|vw|px|qx|rx|sx|vx|wx|y",
    ),
    "CBD": (
        "u|qsx|rsx|psvx|ptvx|qtvx|rtvx|pswx|ptwx|qtwx|rtwx|qy|ry|pvy|pwy",
        "pqs|prs|t|psv|qsv|rsv|sw|pqx|prx|psx|pvx|qvx|rvx|svx|pwx|qwx|rwx|psy|svy|pxy|vxy|wxy",
        "p|s|v|w|x",
        "q|r|ps|pv|sv|pw|vw|px|sx|vx|wx|y",
    ),
    "CDB": (
        "u|rt|rsw|qstx|psvx|qsvx|rsvx|ptvx|qtvx|pswx|qswx|ptwx|qtwx|qty|psvy|qsvy|rsvy|ptvy|pswy|qswy|ptwy",
        "r|t|psv|qsv|pw|sw|psx|qsx|pvx|qvx|svx|qwx|qy|psy|pvy|svy",
        "p|s|v|w|x",
        "q|ps|pv|sv|prw|ptw|vw|px|sx|vx|wx|y",
    ),
    "DBC": (
        "u|prt|rw|qsw|qtw|rvx|psvx|qsvx|ptvx|qtvx|pswx|ptwx|rvy|psvy|qsvy|ptvy|qtvy|pswy|ptwy",
        "pr|qr|qs|rs|t|psv|pw|qw|sw|psx|pvx|qvx|svx|psy|pvy|qvy|svy",
        "p|q|r|s|v|w|x",
        "pq|ps|pv|qv|rv|sv|ptw|vw|px|qx|rx|sx|vx|wx|y",
    ),
    "DCB": (
        "u|rt|qsw|rsw|qtw|psvx|qsvx|rsvx|ptvx|qtvx|pswx|ptwx|psvy|qsvy|rsvy|ptvy|qtvy|pswy|ptwy",
        "r|qs|t|psv|pw|qw|sw|psx|pvx|qvx|svx|psy|pvy|qvy|svy",
        "p|q|s|v|w|x",
        "pq|ps|pv|qv|sv|prw|ptw|vw|px|qx|sx|vx|wx|y",
    ),
}
assert set(layers)=={''.join(p) for p in permutations('BCD')}

def actual(order):
    # The mask of earlier A-recipients is added to miss;
    # the mask of later A-recipients is added to need.
    def mask(word):
        return 1 + sum(1<<"ABCD".index(c) for c in word)
    miss = tuple(mask(order[:i]) for i in range(4)) + (2,14,4,12,8,10)
    need = tuple(mask(order[i:]) for i in range(4)) + (6,2,12,4,8,8)
    source = (1,1,1,1,2,2,4,4,8,8)
    virtual = (8,)
    target = 4
    return miss,need,source,virtual,target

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
        miss,need,source,virtual,target=actual(key)
        print("case",key, "source",list(source))
        print("miss",list(miss), "need",list(need))
        print("virtual", [names[j] for j in virtual], "target", names[target])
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
                    if need[j]&~k:continue
                    if j in virtual and not (s>>target&1 or not need[target]&~k):
                        continue
                    expanded|=1<<j
                    if s>>j&1:parents|=source[j]
                assert parents.bit_count()<=out[s].bit_count()-(out[expanded]&~k).bit_count()
    print("Verified",len(layers)*16384,"pointwise tests and",len(layers)*1024,"masks.")

if __name__=="__main__":verify()
