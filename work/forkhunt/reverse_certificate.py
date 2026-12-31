"""Reverse triangle, actual DA AB AC BC. Layer certificates for virtual
modes dagger=BD CD, bow=BD DC, low=DB CD with no D on B-late,
high=DB CD with DB landing on B-late. f=AB<AC, g=BC<BD.
In bow, z=true means BD lands in the earliest D cone.
The D cut at a virtual contact is always truncated at DA.
"""
from itertools import product
names = 'pqrustvwxy'
caps = {"dagger":(3,1,2,0),"bow":(2,1,3,0),"low":(2,1,3,0),"high":(1,3,2,0)}
def actual(mode,f,g,z):
    # row code is owner, forbidden senders, always required, virtual targets
    A=[(1,1,7,()),(1,3 if f else 5,5 if f else 3,()),(1,7,1,())]
    if mode in ("dagger","bow"):
        dst=8 if mode=="dagger" else 7 if z else 8
        B=[(2,2,6,(dst,)),(2,6,2,(dst,)) if g else (2,10,6,()),(2,14,2,())]
    else:
        B=[(2,2,6,()),(2,14 if mode=="low" else 6,2,())]
    if mode=="dagger":
        C=[(4,4,4,(8,)),(4,12,4,())]
        D=[(8,8,9,()),(8,15,8,())]
    elif mode=="bow":
        C=[(4,4,4,())]
        D=[(8,8,9,(6,)),(8,12,9,()),(8,15,8,())]
    else:
        high=mode=="high"
        C=[(4,4,4,(7,)),(4,12,4,())]
        D=[(8,8,9,(4 if high else 3,)),(8,14 if high else 10,9,()),(8,15,8,())]
    return A+B+C+D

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
    cases={(mode,f,g,z) for mode in caps for f in range(2)
           for g in range(2 if mode in ("dagger","bow") else 1)
           for z in range(2 if mode=="bow" else 1)}
    assert set(layers)==cases
    for key in layers:
        mode,f,g,z=key
        X=actual(*key)
        out=layer_table(key)
        def can(j,s,k):
            if X[j][2]&~k:return False
            if mode=="low" and j==5:
                return bool(s&384 or k&9==9)
            return all(s>>dst&1 or can(dst,s,k) for dst in X[j][3])
        for s in range(1024):
            m=0
            for j in range(10):
                if s>>j&1:m|=X[j][1]
                assert out[s]&~out[s|1<<j]==0
            for i in range(4):
                if out[s]>>i&1:assert caps[mode][i]+m.bit_count()>=4
            for k in range(16):
                expanded=s
                parents=0
                for j in range(10):
                    if not can(j,s,k):continue
                    expanded|=1<<j
                    if s>>j&1:parents|=X[j][0]
                assert parents.bit_count()<=out[s].bit_count()-(out[expanded]&~k).bit_count(),(key,s,k)
    print("Verified",len(cases),"tables,",len(cases)*16384,"tests")

layers={

    ('dagger', 1, 1, 0): (
        "p|q|r|u|s|v|x",
        "pqr|pru|qru|ps|qs|rs|t|pqv|prv|puv|quv|ruv|pqw|prw|puw|quw|ruw|usw|pvw|uvw|svw|pqx|pux|qux|sx|pvx|uvx|pwx|uwx",
        "q|pr|pu|ru|ps|us|pv|rv|uv|sv|w|px|ux|vx",
        "prut|qrut|pqst|rst|pust|qust|pqtv|prtv|putv|qutv|rutv|pstv|qstv|psw|qusw|rusw|putw|qutw|rutw|qstw|qvw|rvw|puvw|ptvw|rx|pqsx|pusx|qusx|pqtx|putx|qutx|qvx|puvx|psvx|ptvx|qwx|puwx|ptwx|y",
    ),
    ('dagger', 1, 0, 0): (
        "p|q|r|u|v|x",
        "pqr|pru|qru|ps|qs|t|pqv|prv|puv|quv|ruv|sv|pqw|prw|puw|quw|ruw|sw|pvw|uvw|pqx|pux|qux|pvx|uvx|pwx|uwx",
        "q|pr|pu|ru|s|pv|rv|uv|w|px|ux|vx",
        "rus|prut|qrut|pust|qust|psv|qsv|rsv|pqtv|prtv|putv|qutv|rutv|pusw|qusw|putw|qutw|rutw|qvw|rvw|puvw|ptvw|rx|pqtx|putx|qutx|pstx|qstx|qvx|puvx|ptvx|qwx|puwx|pswx|ptwx|y",
    ),
    ('dagger', 0, 1, 0): (
        "p|q|r|u|s|v|x",
        "qr|qu|pru|ps|qs|rs|t|prv|puv|ruv|pqw|prw|puw|ruw|usw|pvw|qvw|uvw|svw|qx|pux|sx|pvx|uvx|pwx|uwx",
        "pq|pr|pu|qu|ru|ps|us|pv|qv|rv|uv|sv|w|px|ux|vx",
        "pqut|prut|qst|rst|pust|putv|qutv|rutv|pstv|quw|pruw|psw|rusw|putw|rutw|rvw|puvw|qsvw|ptvw|qtvw|rx|qux|qsx|pusx|qtx|putx|puvx|psvx|ptvx|puwx|ptwx|y",
    ),
    ('dagger', 0, 0, 0): (
        "p|q|r|u|v|x",
        "qr|qu|pru|ps|qs|t|prv|puv|ruv|sv|pqw|prw|puw|ruw|sw|pvw|qvw|uvw|qx|pux|pvx|uvx|pwx|uwx",
        "pq|pr|pu|qu|ru|s|pv|qv|rv|uv|w|px|ux|vx",
        "qus|rus|pqut|prut|pust|psv|qsv|rsv|putv|qutv|rutv|quw|pruw|pusw|putw|rutw|rvw|puvw|ptvw|qtvw|rx|qux|qsx|qtx|putx|pstx|puvx|ptvx|puwx|pswx|ptwx|y",
    ),
    ('bow', 1, 1, 1): (
        "q|r|pu|ps|us|pv|uv|sv|pw|uw|vw|x",
        "pqr|pru|qru|ps|qs|rus|t|pqv|prv|puv|quv|ruv|rsv|pqw|prw|puw|quw|ruw|sw|pvw|uvw|pqx|pux|qux|usx|pvx|uvx|svx|pwx|uwx",
        "p|q|u|s|v|w",
        "prut|qrut|pqst|prst|qrst|pust|qust|rust|putv|qutv|rutv|pstv|qstv|rstv|qrw|pruw|pqsw|prsw|pusw|qusw|rusw|pqtw|prtw|putw|qutw|rutw|qvw|rvw|puvw|psvw|ptvw|qx|rx|pux|psx|ptvx|ptwx|y",
    ),
    ('bow', 1, 1, 0): (
        "q|r|pu|s|pv|uv|pw|uw|vw|x",
        "pqr|pru|qru|ps|qs|rs|t|pqv|prv|puv|quv|ruv|pqw|prw|puw|quw|ruw|sw|pvw|uvw|pqx|pux|qux|sx|pvx|uvx|pwx|uwx",
        "p|q|u|v|w",
        "prut|qrut|qst|rst|pust|putv|qutv|rutv|pstv|qrw|pruw|psw|qsw|rsw|pqtw|prtw|putw|qutw|rutw|qvw|rvw|puvw|ptvw|qx|rx|pux|psvx|ptvx|ptwx|y",
    ),
    ('bow', 1, 0, 1): (
        "q|r|pu|ps|us|pv|uv|pw|uw|sw|vw|x",
        "pqr|pru|qru|ps|qs|rus|t|pqv|prv|puv|quv|ruv|sv|pqw|prw|puw|quw|ruw|rsw|pvw|uvw|pqx|pux|qux|usx|pvx|uvx|pwx|uwx|swx",
        "p|q|u|s|v|w",
        "prus|qrus|prut|qrut|pust|qust|rust|pusv|qusv|rusv|putv|qutv|rutv|qrw|pruw|prsw|pqtw|prtw|putw|qutw|rutw|pstw|qstw|rstw|qvw|rvw|puvw|psvw|ptvw|qx|rx|pux|psx|ptvx|ptwx|y",
    ),
    ('bow', 1, 0, 0): (
        "q|r|pu|ps|us|pv|uv|pw|uw|sw|vw|x",
        "pqr|pru|qru|ps|qs|rus|t|pqv|prv|puv|quv|ruv|sv|pqw|prw|puw|quw|ruw|rsw|pvw|uvw|pqx|pux|qux|usx|pvx|uvx|pwx|uwx|swx",
        "p|q|u|s|v|w",
        "prus|qrus|prut|qrut|pust|qust|rust|pusv|qusv|rusv|putv|qutv|rutv|qrw|pruw|prsw|pqtw|prtw|putw|qutw|rutw|pstw|qstw|rstw|qvw|rvw|puvw|psvw|ptvw|qx|rx|pux|psx|ptvx|ptwx|y",
    ),
    ('bow', 0, 1, 1): (
        "q|r|pu|ps|us|pv|uv|sv|pw|uw|vw|x",
        "qr|qu|pru|ps|qs|rus|t|prv|puv|ruv|rsv|qw|prw|puw|ruw|sw|pvw|uvw|qx|pux|usx|pvx|uvx|svx|pwx|uwx",
        "p|u|s|v|w",
        "pqut|prut|pqst|prst|pust|qust|rust|putv|qutv|rutv|pstv|qstv|rstv|pqrw|quw|pruw|pqsw|prsw|pusw|rusw|pqtw|prtw|putw|rutw|rvw|puvw|psvw|qsvw|ptvw|qtvw|rx|pux|qux|psx|qsx|qtx|ptvx|ptwx|y",
    ),
    ('bow', 0, 1, 0): (
        "q|r|pu|s|pv|uv|pw|uw|vw|x",
        "qr|qu|pru|ps|qs|rs|t|prv|puv|ruv|qw|prw|puw|ruw|sw|pvw|uvw|qx|pux|sx|pvx|uvx|pwx|uwx",
        "p|u|v|w",
        "pqut|prut|qst|rst|pust|putv|qutv|rutv|pstv|pqrw|quw|pruw|psw|qsw|rsw|pqtw|prtw|putw|rutw|rvw|puvw|ptvw|qtvw|rx|pux|qux|qsx|qtx|psvx|ptvx|ptwx|y",
    ),
    ('bow', 0, 0, 1): (
        "q|r|pu|ps|us|pv|uv|pw|uw|sw|vw|x",
        "qr|qu|pru|ps|qs|rus|t|prv|puv|ruv|sv|qw|prw|puw|ruw|rsw|pvw|uvw|qx|pux|usx|pvx|uvx|pwx|uwx|swx",
        "p|u|s|v|w",
        "qus|prus|pqut|prut|pust|rust|pusv|rusv|putv|qutv|rutv|pqrw|quw|pruw|qsw|prsw|pqtw|prtw|putw|rutw|pstw|rstw|rvw|puvw|psvw|ptvw|qtvw|rx|pux|qux|psx|qsx|qtx|ptvx|ptwx|y",
    ),
    ('bow', 0, 0, 0): (
        "q|r|pu|ps|us|pv|uv|pw|uw|sw|vw|x",
        "qr|qu|pru|ps|qs|rus|t|prv|puv|ruv|sv|qw|prw|puw|ruw|rsw|pvw|uvw|qx|pux|usx|pvx|uvx|pwx|uwx|swx",
        "p|u|s|v|w",
        "qus|prus|pqut|prut|pust|rust|pusv|rusv|putv|qutv|rutv|pqrw|quw|pruw|qsw|prsw|pqtw|prtw|putw|rutw|pstw|rstw|rvw|puvw|psvw|ptvw|qtvw|rx|pux|qux|psx|qsx|qtx|ptvx|ptwx|y",
    ),
    ('high', 1, 0, 0): (
        "r|ps|qus|qt|put|qv|puv|ptv|utv|stv|qw|puw|sw|ptw|utw|pvw|uvw|x",
        "p|u|s|t|w",
        "q|pu|prs|us|pt|ut|st|v|pw|uw|tw|psx",
        "pqtv|prtv|putv|qutv|rutv|pstv|qstv|rstv|pqrw|pruw|qruw|qsw|rsw|pusw|pqtw|prtw|putw|qutw|rutw|pstw|pqvw|prvw|puvw|quvw|ruvw|psvw|px|qx|rx|y",
    ),
    ('high', 0, 0, 0): (
        "r|qu|ps|qs|put|pqv|puv|ptv|qtv|utv|stv|qw|puw|sw|ptw|utw|pvw|uvw|x",
        "p|q|u|s|t|w",
        "pq|pu|qu|prs|us|pt|qt|ut|st|v|pw|uw|tw|psx",
        "prtv|qrtv|putv|qutv|rutv|pstv|qstv|rstv|qrw|quw|pruw|qsw|rsw|pusw|prtw|putw|rutw|pstw|prvw|puvw|ruvw|psvw|px|qx|rx|y",
    ),
    ('low', 1, 0, 0): (
        "q|r|pu|pt|ut|pv|tv|pw|uw|tw|vw|x",
        "pqr|pru|qru|s|pqt|prt|put|qut|rut|pqv|prv|uv|ptv|pqw|prw|puw|quw|ptw|utw|pvw|pqx|pux|qux|ptx|utx|pvx|pwx|qwx|twx|vwx|qrwy|qtwy|rtwy|qvwy|rvwy",
        "p|q|u|t|v|w",
        "pqst|prst|pust|qust|rust|qtv|rtv|putv|pstv|qrw|ruw|pqsw|prsw|pusw|qusw|qtw|rtw|putw|pstw|qvw|rvw|puvw|psvw|rx|pqsx|pusx|qusx|qtx|putx|pstx|qvx|puvx|psvx|pswx|qswx|ptwx|pvwx|y",
    ),
    ('low', 0, 0, 0): (
        "q|r|pu|pt|ut|pv|tv|pw|uw|tw|vw|x",
        "qr|qu|pru|s|prt|put|rut|pqv|prv|uv|ptv|qtv|qw|prw|puw|ptw|utw|pvw|qx|pux|ptx|utx|pvx|pwx|twx|vwx|rtwy|rvwy",
        "p|u|t|v|w",
        "pust|qust|rust|rtv|putv|qutv|pstv|qstv|pqrw|quw|ruw|pqsw|prsw|pusw|rtw|putw|pstw|qstw|rvw|puvw|psvw|qsvw|qx|rx|pusx|putx|pstx|puvx|psvx|pswx|ptwx|pvwx|y",
    ),
}
if __name__=='__main__':verify()
