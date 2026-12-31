"""AB AC BC DB actual, AD and CD virtual. The first argument lists
the order of the three sends of A. z is true when AD reaches cone x,
and false for y. Since BC < DB, C cannot reach a cone rooted after DB:
a later C contact would carry B, forbidden there. Thus CD hits x.
"""
from itertools import permutations, product

names = "pqrustvwxy"
families = ("pqru","st","vw","xy")
keys = tuple(product((''.join(p) for p in permutations('BCD')),range(2)))
caps = (0,3,2,1)
layers = {
    ("BCD",0): (
        "u|qrw|prsw|prtw|qvw|prvw|psvw|rsvw|ptvw|rtvw|rx|pqtx|pstx|qstx|qvx|psvx|ptvx|qwx|pswx|ptwx|ry|pqty|psty|qsty|qvy|psvy|ptvy|qwy|pswy|ptwy|pvwy|pqxy|psxy|qsxy|pvxy|pwxy",
        "p|s|t|v|x",
        "q|ps|pt|st|pv|sv|tv|w|px|sx|vx",
        "r|pqt|pst|qst|qv|psv|ptv|qw|psw|ptw|pvw|svw|tvw|qx|psx|tx|pvx|svx|pwx|swx|y",
    ),
    ("BCD",1): (
        "u|prw|qrw|qvw|rvw|psvw|ptvw|rx|pqtx|pstx|qstx|qvx|psvx|ptvx|qwx|pswx|ptwx|pqry|prsy|qrsy|pqty|rty|psty|qsty|pqvy|prvy|psvy|qsvy|rsvy|ptvy|qtvy|pqwy|pswy|qswy|rswy|ptwy|qtwy|pvwy|pqxy|psxy|qsxy|pvxy|pwxy",
        "p|q|r|s|t|v|x",
        "q|pr|ps|rs|pt|st|pv|rv|sv|tv|w|px|sx|vx",
        "pqr|prs|qrs|qt|rt|pst|pqv|prv|psv|qsv|rsv|ptv|pqw|pruw|psw|qsw|rsw|ptw|pvw|svw|tvw|pqx|psx|qsx|tx|pvx|svx|pwx|swx|y",
    ),
    ("BDC",0): (
        "u|prt|rst|rv|rw|qvw|psvw|ptvw|pqtx|qrtx|pstx|qstx|qvx|psvx|ptvx|qwx|pswx|ptwx|qry|prsy|pqty|psty|qsty|qvy|psvy|ptvy|qwy|pswy|ptwy|pvwy|pqxy|prxy|psxy|qsxy|rsxy|pvxy|pwxy",
        "p|s|t|v|x",
        "q|r|ps|pt|st|pv|sv|tv|w|px|sx|vx",
        "qr|prs|pqt|prut|pst|qst|qv|prv|psv|rsv|ptv|rtv|qw|psw|ptw|pvw|svw|tvw|qx|prx|psx|rsx|tx|pvx|svx|pwx|swx|y",
    ),
    ("BDC",1): (
        "u|prt|rst|rv|rw|qvw|psvw|ptvw|pqtx|pstx|qstx|qvx|psvx|ptvx|qwx|pswx|ptwx|pqry|prsy|qrsy|pqty|psty|qsty|pqvy|psvy|qsvy|ptvy|qtvy|pqwy|pswy|qswy|ptwy|qtwy|pvwy|pqxy|prxy|psxy|qsxy|rsxy|pvxy|pwxy",
        "p|q|s|t|v|x",
        "q|r|ps|pt|st|pv|sv|tv|w|px|sx|vx",
        "pqr|prs|qrs|qt|prut|pst|pqv|prv|psv|qsv|rsv|ptv|rtv|pqw|psw|qsw|ptw|pvw|svw|tvw|pqx|prx|psx|qsx|rsx|tx|pvx|svx|pwx|swx|y",
    ),
    ("CBD",0): (
        "u|pqrw|pqsw|prsw|pqtw|prtw|prvw|qrvw|psvw|qsvw|rsvw|ptvw|qtvw|rtvw|rx|qsx|qtx|pstx|psvx|ptvx|pswx|ptwx|ry|qsy|qty|psty|psvy|ptvy|pqwy|pswy|ptwy|pvwy|qvwy|qxy|psxy|pvxy|pwxy",
        "p|q|s|t|v|x",
        "pq|ps|qs|pt|st|pv|qv|sv|tv|w|px|sx|vx",
        "r|qs|qt|pst|psv|ptv|pqw|psw|ptw|pvw|qvw|svw|tvw|qx|psx|tx|pvx|svx|pwx|swx|y",
    ),
    ("CBD",1): (
        "u|prw|pqsw|pqtw|rvw|psvw|qsvw|ptvw|qtvw|rx|qsx|qtx|pstx|psvx|ptvx|pswx|ptwx|qry|qsy|prsy|qty|rty|psty|prvy|psvy|rsvy|ptvy|pqwy|pswy|rswy|ptwy|pvwy|qvwy|qxy|psxy|pvxy|pwxy",
        "p|q|r|s|t|v|x",
        "pq|pr|ps|qs|rs|pt|st|pv|qv|rv|sv|tv|w|px|sx|vx",
        "qr|qs|prs|qt|rt|pst|prv|psv|rsv|ptv|pqw|pruw|psw|rsw|ptw|pvw|qvw|svw|tvw|qx|psx|tx|pvx|svx|pwx|swx|y",
    ),
    ("CDB",0): (
        "u|rs|rt|pqsw|pqtw|psvw|qsvw|ptvw|qtvw|qsx|qtx|pstx|psvx|ptvx|pswx|ptwx|qry|qsy|qty|psty|prvy|psvy|ptvy|pqwy|prwy|pswy|ptwy|pvwy|qvwy|rvwy|qxy|rxy|psxy|pvxy|pwxy",
        "p|q|r|s|t|v|x",
        "pq|pr|ps|qs|rs|pt|st|pv|qv|rv|sv|tv|w|px|sx|vx",
        "qr|qs|prs|qt|pst|prv|psv|ptv|pqw|prw|psw|ptw|pvw|qvw|rvw|svw|tvw|qx|rx|psx|tx|pvx|svx|pwx|swx|y",
    ),
    ("CDB",1): (
        "u|rs|rt|pqsw|pqtw|psvw|qsvw|ptvw|qtvw|qsx|qtx|pstx|psvx|ptvx|pswx|ptwx|qry|qsy|qty|psty|prvy|psvy|ptvy|pqwy|prwy|pswy|ptwy|pvwy|qvwy|rvwy|qxy|rxy|psxy|pvxy|pwxy",
        "p|q|r|s|t|v|x",
        "pq|pr|ps|qs|rs|pt|st|pv|qv|rv|sv|tv|w|px|sx|vx",
        "qr|qs|prs|qt|pst|prv|psv|ptv|pqw|prw|psw|ptw|pvw|qvw|rvw|svw|tvw|qx|rx|psx|tx|pvx|svx|pwx|swx|y",
    ),
    ("DBC",0): (
        "u|prt|qrt|qst|rst|rv|qsv|qtv|rw|qsw|qtw|psvw|ptvw|pstx|psvx|ptvx|pswx|ptwx|pqry|pqsy|prsy|psty|qvy|psvy|ptvy|pqwy|pswy|ptwy|pvwy|prxy|qrxy|psxy|qsxy|rsxy|pvxy|pwxy|qwxy",
        "p|q|s|t|v|x",
        "q|r|ps|pt|st|pv|sv|tv|w|px|sx|vx",
        "pqr|pqs|prs|pqt|prut|pst|qv|prv|psv|rsv|ptv|rtv|pqw|psw|ptw|pvw|svw|tvw|prx|qrx|psx|qsx|rsx|tx|pvx|svx|pwx|qwx|swx|y",
    ),
    ("DBC",1): (
        "u|prt|qrt|qst|rst|rv|qsv|qtv|rw|qsw|qtw|psvw|ptvw|pstx|psvx|ptvx|pswx|ptwx|pqry|pqsy|prsy|psty|qvy|psvy|ptvy|pqwy|pswy|ptwy|pvwy|prxy|qrxy|psxy|qsxy|rsxy|pvxy|pwxy|qwxy",
        "p|q|s|t|v|x",
        "q|r|ps|pt|st|pv|sv|tv|w|px|sx|vx",
        "pqr|pqs|prs|pqt|prut|pst|qv|prv|psv|rsv|ptv|rtv|pqw|psw|ptw|pvw|svw|tvw|prx|qrx|psx|qsx|rsx|tx|pvx|svx|pwx|qwx|swx|y",
    ),
    ("DCB",0): (
        "u|rs|rt|qst|qsv|qtv|qsw|qtw|psvw|ptvw|pstx|psvx|ptvx|pswx|ptwx|pqry|pqsy|psty|qvy|prvy|psvy|ptvy|pqwy|prwy|pswy|ptwy|pvwy|rvwy|rxy|psxy|qsxy|pvxy|pwxy|qwxy",
        "p|q|r|s|t|v|x",
        "q|pr|ps|rs|pt|st|pv|rv|sv|tv|w|px|sx|vx",
        "pqr|pqs|prs|pqt|pst|qv|prv|psv|ptv|pqw|prw|psw|ptw|pvw|rvw|svw|tvw|rx|psx|qsx|tx|pvx|svx|pwx|qwx|swx|y",
    ),
    ("DCB",1): (
        "u|rs|rt|qst|qsv|qtv|qsw|qtw|psvw|ptvw|pstx|psvx|ptvx|pswx|ptwx|pqry|pqsy|psty|qvy|prvy|psvy|ptvy|pqwy|prwy|pswy|ptwy|pvwy|rvwy|rxy|psxy|qsxy|pvxy|pwxy|qwxy",
        "p|q|r|s|t|v|x",
        "q|pr|ps|rs|pt|st|pv|rv|sv|tv|w|px|sx|vx",
        "pqr|pqs|prs|pqt|pst|qv|prv|psv|ptv|pqw|prw|psw|ptw|pvw|rvw|svw|tvw|rx|psx|qsx|tx|pvx|svx|pwx|qwx|swx|y",
    ),
}

def actual(order,z):
    def bits(word):
        return 1+sum(1<<'ABCD'.index(c) for c in word)
    miss = tuple(bits(order[:i]) for i in range(4))+(2,6,4,12,8,14)
    need = tuple(bits(order[i:].replace('D','')) for i in range(4))+(6,2,4,4,10,8)
    source = (1,1,1,1,2,2,4,4,8,8)
    def can(j,s,k):
        if j<4 and 'D' in order[j:]:
            return (s>>8&1 or k&10==10) if z else (s>>9&1 or k&8)
        if j==6:
            return s>>8&1 or k&10==10
        return True
    return miss,need,source,can

def layer_table(key):
    out = [0] * 1024
    for i,formula in enumerate(layers[key]):
        for word in formula.split('|'):
            out[sum(1<<names.index(c) for c in word)] |= 1<<i
    for j in range(len(names)):
        for s in range(1024):
            if s>>j&1:
                out[s] |= out[s^(1<<j)]
    return out

def verify():
    assert ''.join(families)==names and set(layers)==set(keys)
    for key in layers:
        miss,need,source,can = actual(*key)
        out = layer_table(key)
        for s in range(1024):
            ban = 0
            for j in range(10):
                if s>>j&1:
                    ban |= miss[j]
                assert out[s]&~out[s|1<<j]==0
            for i in range(4):
                if out[s]>>i&1:
                    assert caps[i]+ban.bit_count()>=4,(key,s,i)
            for k in range(16):
                more,parents = s,0
                for j in range(10):
                    if need[j]&~k or not can(j,s,k):
                        continue
                    more |= 1<<j
                    if s>>j&1:
                        parents |= source[j]
                assert parents.bit_count()+(out[more]&~k).bit_count()<=out[s].bit_count(),(key,s,k)
    print("Verified",16384*len(layers),"label tests and",1024*len(layers),"masks.")

if __name__=="__main__":
    verify()
