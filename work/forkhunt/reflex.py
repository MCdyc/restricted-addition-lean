"""AB AC BC DB actual, DA and CD virtual. f means AB<AC and h
means DA<DB. j=0,1,2 specifies which of p,q,r is hit by DA.
Since BC<DB, every D cone after DB bans C. If the cone hit by DA
is rooted after AC, then AC<DA: all D cones after DA ban C as well.
Otherwise CD may hit either w or x when DA<DB. Both are covered
by one formula in this case, since either type of root precedes DB.
"""
from itertools import product

names = "pqrustvwxy"
families = ("pqr","us","tv","wxy")
keys = tuple(product(range(2),range(2),range(3)))
caps = (1,3,2,0)
layers = {
    (0,0,0): (
        "r|qu|qs|pus|put|pst|pqv|puv|psv|ptv|qtv|utv|stv|qw|puw|usw|ptw|utw|stw|pvw|uvw|svw|usx|utx|stx|qvx|uvx|svx|tvx|uwx|twx|vwx",
        "p|q|u|s|t|w|x",
        "pq|pu|qu|ps|us|pt|qt|ut|st|v|pw|qw|uw|sw|tw|qx|ux|sx|tx|wx",
        "prtv|qrtv|putv|qutv|rutv|pstv|qstv|rstv|pqrw|quw|pruw|psw|rusw|prtw|qrtw|putw|rutw|qstw|rstw|prvw|qrvw|puvw|ruvw|qsvw|rsvw|px|qux|rusx|qtx|rutx|rstx|qrvx|ruvx|qsvx|rsvx|rtvx|ruwx|rtwx|qvwx|rvwx|y",
    ),
    (0,0,1): (
        "r|qu|ps|qs|put|pqv|puv|ptv|qtv|utv|stv|qw|puw|sw|ptw|utw|pvw|uvw|ux|sx|pvx|tvx|wx",
        "p|q|u|s|t|w|x",
        "pq|pu|qu|prs|us|pt|qt|ut|st|v|pw|uw|tw|px|ux|tx",
        "prtv|qrtv|putv|qutv|rutv|pstv|qstv|rstv|qrw|quw|pruw|qsw|rsw|pusw|prtw|putw|rutw|pstw|prvw|puvw|ruvw|psvw|px|qx|rux|rsx|rtvx|rwx|y",
    ),
    (0,0,2): (
        "r|qu|ps|qs|put|pqv|puv|ptv|qtv|utv|stv|qw|puw|sw|ptw|utw|pvw|uvw|x",
        "p|q|u|s|t|w",
        "pq|pu|qu|prs|us|pt|qt|ut|st|v|pw|uw|tw|psx",
        "prtv|qrtv|putv|qutv|rutv|pstv|qstv|rstv|qrw|quw|pruw|qsw|rsw|pusw|prtw|putw|rutw|pstw|prvw|puvw|ruvw|psvw|px|qx|rx|y",
    ),
    (0,1,0): (
        "r|qu|qs|pus|put|pst|pqv|puv|psv|ptv|qtv|qw|puw|usw|ptw|utw|stw|pvw|uvw|svw|qx|pux|ptx|pvx|uwx|twx|vwx",
        "p|q|u|s|t|w|x",
        "pq|pu|qu|ps|us|pt|qt|ut|st|v|pw|qw|uw|sw|tw|px|ux|tx|wx",
        "pqrw|quw|pruw|psw|rusw|prtw|qrtw|putw|rutw|qstw|rstw|prvw|qrvw|puvw|ruvw|qsvw|rsvw|qrx|qux|prux|sx|prtx|utx|prvx|uvx|ruwx|rtwx|rvwx|y",
    ),
    (0,1,1): (
        "r|qu|ps|qs|put|pqv|puv|ptv|qtv|utv|stv|qw|puw|sw|ptw|utw|pvw|uvw|px|qx|tvx|wx",
        "p|q|u|s|t|w|x",
        "pq|pu|qu|prs|us|pt|qt|ut|st|v|pw|uw|tw|prx|ux|tx",
        "prtv|qrtv|putv|qutv|rutv|pstv|qstv|rstv|qrw|quw|pruw|qsw|rsw|pusw|prtw|putw|rutw|pstw|prvw|puvw|ruvw|psvw|qrx|ux|sx|prtx|prvx|rtvx|rwx|y",
    ),
    (0,1,2): (
        "r|qu|ps|qs|put|pqv|puv|ptv|qtv|utv|stv|qw|puw|sw|ptw|utw|pvw|uvw|px|qx|tvx|wx",
        "p|q|u|s|t|w|x",
        "pq|pu|qu|prs|us|pt|qt|ut|st|v|pw|uw|tw|prx|ux|tx",
        "prtv|qrtv|putv|qutv|rutv|pstv|qstv|rstv|qrw|quw|pruw|qsw|rsw|pusw|prtw|putw|rutw|pstw|prvw|puvw|ruvw|psvw|qrx|ux|sx|prtx|prvx|rtvx|rwx|y",
    ),
    (1,0,0): (
        "r|pqs|pus|qus|qt|put|pst|qv|puv|psv|ptv|utv|stv|qw|puw|usw|ptw|utw|stw|pvw|uvw|svw|qsx|usx|utx|stx|uvx|svx|tvx|uwx|twx|vwx",
        "p|u|s|t|w|x",
        "q|pu|ps|us|pt|ut|st|v|pw|uw|sw|tw|ux|sx|tx|wx",
        "pqtv|prtv|putv|qutv|rutv|pstv|qstv|rstv|pqrw|pruw|qruw|psw|qsw|rusw|pqtw|prtw|putw|qutw|rutw|rstw|pqvw|prvw|puvw|quvw|ruvw|rsvw|px|qux|qrsx|rusx|qtx|rutx|rstx|ruvx|qsvx|rsvx|rtvx|qwx|ruwx|rtwx|rvwx|y",
    ),
    (1,0,1): (
        "r|ps|qus|qt|put|qv|puv|ptv|utv|stv|pqw|puw|quw|usw|ptw|utw|stw|pvw|uvw|svw|usx|tx|vx|pwx|uwx",
        "p|u|s|t|w",
        "q|pu|prs|us|pt|ut|st|v|pw|uw|sw|tw|x",
        "pqtv|prtv|putv|qutv|rutv|pstv|qstv|rstv|pqrw|pruw|qruw|qsw|prsw|pusw|rusw|pqtw|prtw|putw|qutw|rutw|pstw|rstw|pqvw|prvw|puvw|quvw|ruvw|psvw|rsvw|px|qx|rusx|rtx|rvx|ruwx|y",
    ),
    (1,0,2): (
        "r|ps|qus|qt|put|qv|puv|ptv|utv|stv|qw|puw|sw|ptw|utw|pvw|uvw|x",
        "p|u|s|t|w",
        "q|pu|prs|us|pt|ut|st|v|pw|uw|tw|psx",
        "pqtv|prtv|putv|qutv|rutv|pstv|qstv|rstv|pqrw|pruw|qruw|qsw|rsw|pusw|pqtw|prtw|putw|qutw|rutw|pstw|pqvw|prvw|puvw|quvw|ruvw|psvw|px|qx|rx|y",
    ),
    (1,1,0): (
        "r|pus|qus|put|qut|pst|qst|qv|puv|psv|puw|quw|usw|ptw|qtw|utw|stw|pvw|uvw|svw|pux|qux|ptx|qtx|pvx|uwx|twx|vwx",
        "p|u|s|t|w|x",
        "q|pu|ps|us|pt|ut|st|v|pw|uw|sw|tw|px|ux|tx|wx",
        "psw|qsw|putw|qutw|rutw|rstw|puvw|quvw|ruvw|rsvw|sx|utx|uvx|y",
    ),
    (1,1,1): (
        "r|pus|qus|put|qut|pst|qst|qv|puv|psv|puw|quw|usw|ptw|qtw|utw|stw|pvw|uvw|svw|pux|qux|ptx|qtx|pvx|uwx|twx|vwx",
        "p|u|s|t|w|x",
        "q|pu|ps|us|pt|ut|st|v|pw|uw|sw|tw|px|ux|tx|wx",
        "psw|qsw|putw|qutw|rutw|rstw|puvw|quvw|ruvw|rsvw|sx|utx|uvx|y",
    ),
    (1,1,2): (
        "r|ps|qus|qt|put|qv|puv|ptv|utv|stv|qw|puw|sw|ptw|utw|pvw|uvw|px|qux|tvx|wx",
        "p|u|s|t|w|x",
        "q|pu|prs|us|pt|ut|st|v|pw|uw|tw|prx|ux|tx",
        "pqtv|prtv|putv|qutv|rutv|pstv|qstv|rstv|pqrw|pruw|qruw|qsw|rsw|pusw|pqtw|prtw|putw|qutw|rutw|pstw|pqvw|prvw|puvw|quvw|ruvw|psvw|pqx|ux|sx|qtx|prtx|prvx|rtvx|qwx|rwx|y",
    ),
}

def actual(f,h,target):
    mid = h and (target==0 or target==1 and f)
    miss = (1,3 if f else 5,7,2,6,4,12,8,(9 if mid else 13) if h else 14,15)
    need = (7,5 if f else 3,1,6,2,4,4,10,10 if h else 8,8)
    source = (1,1,1,2,2,4,4,8,8,8)
    def can(j,s,k):
        a = s>>target&1 or need[target]&~k==0
        if j==7 or j==8 and not h:
            return a
        if j==5:
            return (s>>7&3 or k&10==10) if mid else (s>>7&1 or k&10==10 and a)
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
