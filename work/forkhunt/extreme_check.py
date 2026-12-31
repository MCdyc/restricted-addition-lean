"""Independent checks for a universal source or sink. See extreme.md."""
from itertools import product,permutations
N='pqrustvwxy'
A,B,C,D=1,2,4,8
def source(f,cd,db):
    o=list(permutations((B,C,D)))[f]
    X=[[A,A+sum(o[:j]),A+sum(o[j:]),[]] for j in range(4)]
    X.extend([[B,B,B+C,[]],[B,B+C,B,[]],
              [C,C,C,[8+cd]],[C,C+D,C,[]],
              [D,D,D,[4+db]],[D,D+B,D,[]]])
    return X
def sink(f,cd,db):
    X=[[A,A,A,[]]]
    for h,(i,j,k) in enumerate([(B,C,None),(C,D,7+cd),(D,B,1+db)]):
        # bit h set = first the sink, then the other outgoing transfer
        cut=bool(f>>h&1)
        o=(A,j) if cut else (j,A)
        for q in range(3):
            yes=j in o[q:]
            X.append([i,i+sum(o[:q]),i+(A if A in o[q:] else 0)+(j if yes and k==None else 0),
                      [k] if yes and k!=None else []])
    return X


def data(mode,f,cd,db,kind):
    X=mode(f,cd,db)
    if mode==source:
        if kind==0:X[5][1]|=D
        else:X[9][1]|=C
        cap=(0,1,3,2) if kind==0 else (0,3,2,1)
    else:
        if kind==0:
            for j in [2,3]:
                if X[j][1]&C:X[j][1]|=D
        else:
            for j in [8,9]:
                if X[j][1]&B:X[j][1]|=C
        cap=(3,0,2,1) if kind==0 else (3,2,1,0)
    return X,cap
def configs(mode):
    for f in range(6 if mode==source else 8):
        dbcut=1 if mode==source else 1+(f&1)
        cdcut=1 if mode==source else 1+(f>>2&1)
        L=2 if mode==source else 3
        for cd,db in product(range(L),range(L)):
            kind=int(db>=dbcut)
            if kind==1 and cd>=cdcut:continue
            yield (f,cd,db,kind)


names=N
layers={
    (source,(0, 0, 0, 0)): ('u|pqrt|prst|qrst|qtv|prtv|pstv|rstv|qrw|prsw|prtw|qvw|rvw|psvw|ptvw|rx|qtx|pstx|qvx|psvx|ptvx|qwx|pswx|ptwx|ry|pqty|psty|qsty|pvy|qvy|qwy|pswy|ptwy|ptxy|pwxy', 'pqr|prs|qrs|t|qv|prv|psv|rsv|pw|sw|ruvw|qx|prx|psx|pvx|rvx|svx|rwx|pqy|psy|qsy|puvy|svy|vwy|pxy|vxy|wxy', 'p|q|s|v|w|x', 'q|r|ps|pv|sv|ptw|vw|px|sx|vx|wx|y'),
    (source,(0, 0, 1, 1)): ('u|qrw|prsw|prtw|qvw|prvw|psvw|rsvw|ptvw|rtvw|rx|pqtx|pstx|qstx|qvx|psvx|ptvx|qwx|pswx|ptwx|ry|pqty|psty|qsty|qvy|psvy|ptvy|qwy|pswy|ptwy|pvwy|pqxy|psxy|qsxy|pvxy|pwxy', 'p|s|t|v|x', 'q|ps|pt|st|pv|sv|tv|w|px|sx|vx', 'r|pqt|pst|qst|qv|psv|ptv|qw|psw|ptw|pvw|svw|tvw|qx|psx|tx|pvx|svx|pwx|swx|y'),
    (source,(0, 1, 0, 0)): ('u|pqrt|prst|qrst|pqtv|prtv|pstv|qstv|rstv|qrw|prsw|prtw|qvw|rvw|psvw|ptvw|rx|qtx|pstx|qvx|psvx|ptvx|qwx|pswx|ptwx|ry|pqty|psty|qsty|qvy|psvy|ptvy|qwy|pswy|ptwy|ptxy|pvxy|pwxy', 'pqr|prs|qrs|t|pqv|prv|psv|qsv|rsv|pw|sw|qx|prx|psx|pvx|rvx|svx|rwx|pqy|psy|qsy|pvy|svy|pxy|vxy|wxy', 'p|q|s|v|w|x', 'q|r|ps|pv|sv|ptw|vw|px|sx|vx|wx|y'),
    (source,(1, 0, 0, 0)): ('u|prt|rst|rv|qtv|pstv|rw|qvw|psvw|ptvw|qtx|pstx|qvx|psvx|ptvx|qwx|pswx|ptwx|pqty|psty|qsty|pvy|qvy|qwy|pswy|ptwy|ptxy|rtxy|pwxy', 'pr|rs|t|qv|psv|pw|sw|qx|psx|pvx|svx|pqy|psy|qsy|rvy|puvy|svy|vwy|pxy|rxy|vxy|wxy', 'p|q|r|s|v|w|x', 'q|ps|prut|pv|rv|sv|ptw|vw|px|rx|sx|vx|wx|y'),
    (source,(1, 0, 1, 1)): ('u|prt|rst|rv|rw|qvw|psvw|ptvw|pqtx|qrtx|pstx|qstx|qvx|psvx|ptvx|qwx|pswx|ptwx|qry|prsy|pqty|psty|qsty|qvy|psvy|ptvy|qwy|pswy|ptwy|pvwy|pqxy|prxy|psxy|qsxy|rsxy|pvxy|pwxy', 'p|s|t|v|x', 'q|r|ps|pt|st|pv|sv|tv|w|px|sx|vx', 'qr|prs|pqt|prut|pst|qst|qv|prv|psv|rsv|ptv|rtv|qw|psw|ptw|pvw|svw|tvw|qx|prx|psx|rsx|tx|pvx|svx|pwx|swx|y'),
    (source,(1, 1, 0, 0)): ('u|prt|rst|rv|pqtv|pstv|qstv|rw|qvw|psvw|ptvw|qtx|pstx|qvx|psvx|ptvx|qwx|pswx|ptwx|pqty|psty|qsty|qvy|psvy|ptvy|qwy|pswy|ptwy|ptxy|rtxy|pvxy|pwxy', 'pr|rs|t|pqv|psv|qsv|pw|sw|qx|psx|pvx|svx|pqy|psy|qsy|pvy|svy|pxy|rxy|vxy|wxy', 'p|q|r|s|v|w|x', 'q|ps|prut|pv|rv|sv|ptw|vw|px|rx|sx|vx|wx|y'),
    (source,(2, 0, 0, 0)): ('u|qrt|pqst|prst|prtv|pstv|qstv|rstv|pqrw|pqsw|prsw|qrsw|pqtw|prtw|rvw|psvw|qsvw|ptvw|qtvw|rx|qsx|qtx|pstx|psvx|ptvx|pswx|ptwx|qy|ry|psty|pvy|pswy|ptwy|ptxy|pwxy', 'qr|qs|prs|t|prv|psv|rsv|pw|sw|qvw|ruvw|qx|prx|psx|pvx|rvx|svx|rwx|quy|psy|puvy|svy|vwy|pxy|vxy|wxy', 'p|s|v|w|x', 'q|r|ps|pv|sv|ptw|vw|px|sx|vx|wx|y'),
    (source,(2, 0, 1, 1)): ('u|pqrw|pqsw|prsw|pqtw|prtw|prvw|qrvw|psvw|qsvw|rsvw|ptvw|qtvw|rtvw|rx|qsx|qtx|pstx|psvx|ptvx|pswx|ptwx|ry|qsy|qty|psty|psvy|ptvy|pqwy|pswy|ptwy|pvwy|qvwy|qxy|psxy|pvxy|pwxy', 'p|q|s|t|v|x', 'pq|ps|qs|pt|st|pv|qv|sv|tv|w|px|sx|vx', 'r|qs|qt|pst|psv|ptv|pqw|psw|ptw|pvw|qvw|svw|tvw|qx|psx|tx|pvx|svx|pwx|swx|y'),
    (source,(2, 1, 0, 0)): ('u|qrt|pqst|prst|prtv|pstv|qstv|rstv|pqrw|pqsw|prsw|qrsw|pqtw|prtw|rvw|psvw|qsvw|ptvw|qtvw|rx|qsx|qtx|pstx|psvx|ptvx|pswx|ptwx|ry|qsy|qty|psty|psvy|ptvy|pswy|ptwy|qxy|ptxy|pvxy|pwxy', 'qr|qs|prs|t|prv|psv|rsv|pw|sw|qvw|qx|prx|psx|pvx|rvx|svx|rwx|qy|psy|pvy|svy|pxy|vxy|wxy', 'p|s|v|w|x', 'q|r|ps|pv|sv|ptw|vw|px|sx|vx|wx|y'),
    (source,(3, 0, 0, 0)): ('u|rs|rt|pqst|pstv|qstv|pqsw|pqtw|psvw|qsvw|ptvw|qtvw|qsx|qtx|pstx|psvx|ptvx|pswx|ptwx|qy|psty|pvy|prwy|pswy|ptwy|rvwy|prxy|ptxy|rvxy|pwxy|rwxy', 'r|qs|t|psv|pw|sw|qvw|qx|psx|pvx|svx|quy|psy|puvy|svy|vwy|pxy|vxy|wxy', 'p|s|v|w|x', 'q|ps|pv|sv|prw|ptw|vw|px|sx|vx|wx|y'),
    (source,(3, 0, 1, 1)): ('u|rs|rt|pqsw|pqtw|psvw|qsvw|ptvw|qtvw|qsx|qtx|pstx|psvx|ptvx|pswx|ptwx|qry|qsy|qty|psty|prvy|psvy|ptvy|pqwy|prwy|pswy|ptwy|pvwy|qvwy|rvwy|qxy|rxy|psxy|pvxy|pwxy', 'p|q|r|s|t|v|x', 'pq|pr|ps|qs|rs|pt|st|pv|qv|rv|sv|tv|w|px|sx|vx', 'qr|qs|prs|qt|pst|prv|psv|ptv|pqw|prw|psw|ptw|pvw|qvw|rvw|svw|tvw|qx|rx|psx|tx|pvx|svx|pwx|swx|y'),
    (source,(3, 1, 0, 0)): ('u|rs|rt|pqst|pstv|qstv|pqsw|pqtw|psvw|qsvw|ptvw|qtvw|qsx|qtx|pstx|psvx|ptvx|pswx|ptwx|qry|qsy|qty|psty|prvy|psvy|ptvy|prwy|pswy|ptwy|qxy|prxy|ptxy|pvxy|rvxy|pwxy|rwxy', 'r|qs|t|psv|pw|sw|qvw|qx|psx|pvx|svx|qy|psy|pvy|svy|pxy|vxy|wxy', 'p|s|v|w|x', 'q|ps|pv|sv|prw|ptw|vw|px|sx|vx|wx|y'),
    (source,(4, 0, 0, 0)): ('u|prt|qrt|qst|rst|rv|qsv|qtv|pstv|rw|qsw|qtw|psvw|ptvw|pstx|psvx|ptvx|pswx|ptwx|pqty|psty|pvy|qvy|pqwy|pswy|ptwy|ptxy|qtxy|rtxy|pwxy|qwxy', 'pr|qr|qs|rs|t|qv|psv|pw|qw|sw|psx|pvx|svx|pqy|psy|rvy|puvy|svy|vwy|pxy|qxy|rxy|vxy|wxy', 'p|q|r|s|v|w|x', 'pq|ps|prut|pv|qv|rv|sv|ptw|vw|px|qx|rx|sx|vx|wx|y'),
    (source,(4, 0, 1, 1)): ('u|prt|qrt|qst|rst|rv|qsv|qtv|rw|qsw|qtw|psvw|ptvw|pstx|psvx|ptvx|pswx|ptwx|pqry|pqsy|prsy|psty|qvy|psvy|ptvy|pqwy|pswy|ptwy|pvwy|prxy|qrxy|psxy|qsxy|rsxy|pvxy|pwxy|qwxy', 'p|q|s|t|v|x', 'q|r|ps|pt|st|pv|sv|tv|w|px|sx|vx', 'pqr|pqs|prs|pqt|prut|pst|qv|prv|psv|rsv|ptv|rtv|pqw|psw|ptw|pvw|svw|tvw|prx|qrx|psx|qsx|rsx|tx|pvx|svx|pwx|qwx|swx|y'),
    (source,(4, 1, 0, 0)): ('u|prt|qrt|qst|rst|rv|qsv|qtv|pstv|rw|qsw|qtw|psvw|ptvw|pstx|psvx|ptvx|pswx|ptwx|pqty|psty|pqvy|psvy|ptvy|pqwy|pswy|ptwy|ptxy|qtxy|rtxy|pvxy|qvxy|pwxy|qwxy', 'pr|qr|qs|rs|t|qv|psv|pw|qw|sw|psx|pvx|svx|pqy|psy|pvy|svy|pxy|qxy|rxy|vxy|wxy', 'p|q|r|s|v|w|x', 'pq|ps|prut|pv|qv|rv|sv|ptw|vw|px|qx|rx|sx|vx|wx|y'),
    (source,(5, 0, 0, 0)): ('u|rs|rt|qst|qsv|qtv|pstv|qsw|qtw|psvw|ptvw|pstx|psvx|ptvx|pswx|ptwx|pqry|pqty|psty|pvy|qvy|pqwy|prwy|pswy|ptwy|rvwy|prxy|qrxy|ptxy|qtxy|rvxy|pwxy|qwxy|rwxy', 'r|qs|t|qv|psv|pw|qw|sw|psx|pvx|svx|pqy|psy|puvy|svy|vwy|pxy|qxy|vxy|wxy', 'p|q|s|v|w|x', 'pq|ps|pv|qv|sv|prw|ptw|vw|px|qx|sx|vx|wx|y'),
    (source,(5, 0, 1, 1)): ('u|rs|rt|qst|qsv|qtv|qsw|qtw|psvw|ptvw|pstx|psvx|ptvx|pswx|ptwx|pqry|pqsy|psty|qvy|prvy|psvy|ptvy|pqwy|prwy|pswy|ptwy|pvwy|rvwy|rxy|psxy|qsxy|pvxy|pwxy|qwxy', 'p|q|r|s|t|v|x', 'q|pr|ps|rs|pt|st|pv|rv|sv|tv|w|px|sx|vx', 'pqr|pqs|prs|pqt|pst|qv|prv|psv|ptv|pqw|prw|psw|ptw|pvw|rvw|svw|tvw|rx|psx|qsx|tx|pvx|svx|pwx|qwx|swx|y'),
    (source,(5, 1, 0, 0)): ('u|rs|rt|qst|qsv|qtv|pstv|qsw|qtw|psvw|ptvw|pstx|psvx|ptvx|pswx|ptwx|pqry|pqty|psty|pqvy|prvy|psvy|ptvy|pqwy|prwy|pswy|ptwy|prxy|qrxy|ptxy|qtxy|pvxy|qvxy|rvxy|pwxy|qwxy|rwxy', 'r|qs|t|qv|psv|pw|qw|sw|psx|pvx|svx|pqy|psy|pvy|svy|pxy|qxy|vxy|wxy', 'p|q|s|v|w|x', 'pq|ps|pv|qv|sv|prw|ptw|vw|px|qx|sx|vx|wx|y'),
    (sink,(0, 0, 0, 0)): ('p|q|r|s|t|w|x', 'pr|u|pqt|pqv|qrv|qsv|rsv|qtv|rtv|pqsw|qvw|rvw|pqsx|pstx|qvx|svx|pswx|ptwx|vwx|pqsy|qrsy|psty|qsty|rsty|psvy|stvy|qrwy|pswy|qswy|rswy|ptwy|qtwy|rtwy|pvwy|svwy|tvwy|rxy|qsxy|qtxy|stxy|swxy|twxy', 'pq|qr|ps|qs|rs|t|v|pw|qw|rw|sw|qx|sx|wx', 'pqs|qrs|pst|qst|rst|psv|qusv|rusv|stv|pqw|qrw|psw|qsw|rsw|ptw|qtw|rtw|pvw|quvw|ruvw|svw|tvw|px|rx|sx|tx|quvx|uvwx|y'),
    (sink,(0, 0, 1, 1)): ('p|q|r|s|t|w|x', 'pq|r|u|ps|qs|qt|st|pw|qw|sw|tw|qx|sx|wx', 'pqr|pqu|qru|pqs|prs|pus|qus|rus|pt|qt|rt|ust|v|pqw|qrw|quw|psw|qsw|rsw|usw|utw|qrx|qux|qsx|rsx|usx|tx|qwx|swx', 'pqst|prst|pust|qust|rust|pqsv|prsv|pusv|qusv|rusv|qstv|rstv|ustv|prw|puw|ruw|pqsw|qusw|pqtw|qutw|pqvw|qrvw|quvw|qsvw|rsvw|usvw|qtvw|rtvw|utvw|px|rux|qusx|qutx|ustx|qrvx|quvx|qsvx|rsvx|usvx|tvx|uwx|qvwx|svwx|y'),
    (sink,(0, 0, 2, 1)): ('p|q|r|s|t|w|x', 'pq|r|u|ps|qs|qt|st|pw|qw|sw|tw|qx|sx|wx', 'pqr|pqu|qru|pqs|prs|pus|qus|rus|pt|qt|rt|ust|v|pqw|qrw|quw|psw|qsw|rsw|usw|utw|qrx|qux|qsx|rsx|usx|tx|qwx|swx', 'pqst|prst|pust|qust|rust|pqsv|prsv|pusv|qusv|rusv|qstv|rstv|ustv|prw|puw|ruw|pqsw|qusw|pqtw|qutw|pqvw|qrvw|quvw|qsvw|rsvw|usvw|qtvw|rtvw|utvw|px|rux|qusx|qutx|ustx|qrvx|quvx|qsvx|rsvx|usvx|tvx|uwx|qvwx|svwx|y'),
    (sink,(0, 1, 0, 0)): ('p|q|r|s|t|w|x', 'pr|u|pqt|pqv|qrv|qsv|rsv|qtv|rtv|pqsw|qvw|rvw|pqsx|qvx|pswx|ptwx|vwx|pqsy|qrsy|qsty|rsty|qrwy|pswy|qswy|rswy|ptwy|qtwy|rtwy|pvwy|svwy|tvwy|rxy|qsxy|qtxy|swxy|twxy', 'pq|qr|ps|qs|rs|t|v|pw|qw|rw|sw|qx|sx|wx', 'pqs|qrs|pst|qst|rst|psv|qusv|rusv|stv|pqw|qrw|psw|qsw|rsw|ptw|qtw|rtw|pvw|quvw|ruvw|svw|tvw|px|rx|sx|tx|quvx|uvwx|y'),
    (sink,(0, 2, 0, 0)): ('p|q|r|s|t|w|x', 'pr|u|pqt|pqv|qrv|qsv|rsv|qtv|rtv|pqsw|qvw|rvw|pqsx|qvx|pswx|ptwx|vwx|pqsy|qrsy|qsty|rsty|qrwy|pswy|qswy|rswy|ptwy|qtwy|rtwy|pvwy|svwy|tvwy|rxy|qsxy|qtxy|swxy|twxy', 'pq|qr|ps|qs|rs|t|v|pw|qw|rw|sw|qx|sx|wx', 'pqs|qrs|pst|qst|rst|psv|qusv|rusv|stv|pqw|qrw|psw|qsw|rsw|ptw|qtw|rtw|pvw|quvw|ruvw|svw|tvw|px|rx|sx|tx|quvx|uvwx|y'),
    (sink,(1, 0, 0, 0)): ('p|q|s|t|w|x', 'u|pqt|rt|pqv|rv|qsv|qtv|pqsw|rsw|qvw|pqsx|rsx|pstx|qvx|svx|pswx|ptwx|vwx|pqsy|prsy|qrsy|psty|qsty|psvy|stvy|pswy|qswy|ptwy|qtwy|pvwy|svwy|tvwy|qsxy|qtxy|stxy|swxy|twxy', 'pq|r|ps|qs|t|v|pw|qw|sw|qx|sx|wx', 'pqs|prs|qrs|pst|qst|rst|psv|qusv|stv|pqw|prw|qrw|psw|qsw|rsw|ptw|qtw|rtw|pvw|quvw|svw|tvw|px|qrx|sx|tx|quvx|rwx|uvwx|y'),
    (sink,(1, 0, 1, 0)): ('p|q|s|t|w|x', 'u|pqt|rt|pqv|rv|qsv|qtv|pqsw|rsw|qvw|pqsx|rsx|pstx|qvx|svx|pswx|ptwx|vwx|pqsy|prsy|qrsy|psty|qsty|psvy|stvy|pswy|qswy|ptwy|qtwy|pvwy|svwy|tvwy|qsxy|qtxy|stxy|swxy|twxy', 'pq|r|ps|qs|t|v|pw|qw|sw|qx|sx|wx', 'pqs|prs|qrs|pst|qst|rst|psv|qusv|stv|pqw|prw|qrw|psw|qsw|rsw|ptw|qtw|rtw|pvw|quvw|svw|tvw|px|qrx|sx|tx|quvx|rwx|uvwx|y'),
    (sink,(1, 0, 2, 1)): ('p|q|s|t|w|x', 'pq|r|u|ps|qs|qt|st|pw|qw|sw|tw|qx|sx|wx', 'pqu|ru|pqs|rs|pus|qus|pt|qt|rt|ust|v|pqw|rw|quw|psw|qsw|usw|utw|qux|qsx|usx|tx|qwx|swx', 'pqst|rst|pust|qust|pqsv|prsv|qrsv|pusv|qusv|qstv|ustv|puw|qruw|pqsw|rsw|qusw|pqtw|rtw|qutw|pqvw|prvw|qrvw|quvw|qsvw|usvw|qtvw|utvw|px|qrx|rsx|qusx|rtx|qutx|ustx|quvx|qsvx|usvx|tvx|rwx|uwx|qvwx|svwx|y'),
    (sink,(1, 1, 0, 0)): ('p|q|s|t|w|x', 'u|pqt|rt|pqv|rv|qsv|qtv|pqsw|rsw|qvw|pqsx|rsx|qvx|pswx|ptwx|vwx|pqsy|prsy|qrsy|qsty|pswy|qswy|ptwy|qtwy|pvwy|svwy|tvwy|qsxy|qtxy|swxy|twxy', 'pq|r|ps|qs|t|v|pw|qw|sw|qx|sx|wx', 'pqs|prs|qrs|pst|qst|rst|psv|qusv|stv|pqw|prw|qrw|psw|qsw|rsw|ptw|qtw|rtw|pvw|quvw|svw|tvw|px|qrx|sx|tx|quvx|rwx|uvwx|y'),
    (sink,(1, 1, 1, 0)): ('p|q|s|t|w|x', 'u|pqt|rt|pqv|rv|qsv|qtv|pqsw|rsw|qvw|pqsx|rsx|qvx|pswx|ptwx|vwx|pqsy|prsy|qrsy|qsty|pswy|qswy|ptwy|qtwy|pvwy|svwy|tvwy|qsxy|qtxy|swxy|twxy', 'pq|r|ps|qs|t|v|pw|qw|sw|qx|sx|wx', 'pqs|prs|qrs|pst|qst|rst|psv|qusv|stv|pqw|prw|qrw|psw|qsw|rsw|ptw|qtw|rtw|pvw|quvw|svw|tvw|px|qrx|sx|tx|quvx|rwx|uvwx|y'),
    (sink,(1, 2, 0, 0)): ('p|q|s|t|w|x', 'u|pqt|rt|pqv|rv|qsv|qtv|pqsw|rsw|qvw|pqsx|rsx|qvx|pswx|ptwx|vwx|pqsy|prsy|qrsy|qsty|pswy|qswy|ptwy|qtwy|pvwy|svwy|tvwy|qsxy|qtxy|swxy|twxy', 'pq|r|ps|qs|t|v|pw|qw|sw|qx|sx|wx', 'pqs|prs|qrs|pst|qst|rst|psv|qusv|stv|pqw|prw|qrw|psw|qsw|rsw|ptw|qtw|rtw|pvw|quvw|svw|tvw|px|qrx|sx|tx|quvx|rwx|uvwx|y'),
    (sink,(1, 2, 1, 0)): ('p|q|s|t|w|x', 'u|pqt|rt|pqv|rv|qsv|qtv|pqsw|rsw|qvw|pqsx|rsx|qvx|pswx|ptwx|vwx|pqsy|prsy|qrsy|qsty|pswy|qswy|ptwy|qtwy|pvwy|svwy|tvwy|qsxy|qtxy|swxy|twxy', 'pq|r|ps|qs|t|v|pw|qw|sw|qx|sx|wx', 'pqs|prs|qrs|pst|qst|rst|psv|qusv|stv|pqw|prw|qrw|psw|qsw|rsw|ptw|qtw|rtw|pvw|quvw|svw|tvw|px|qrx|sx|tx|quvx|rwx|uvwx|y'),
    (sink,(2, 0, 0, 0)): ('p|q|r|s|t|w|x', 'pr|u|rt|pqv|qrv|qsv|rsv|pqsw|pqtw|qstw|rvw|pqsx|pqtx|qstx|svx|ptvx|pswx|ptwx|stwx|pvwx|pqsy|qrsy|qty|psvy|ptvy|stvy|qrwy|pswy|qswy|rswy|ptwy|stwy|pvwy|qvwy|svwy|rxy|qsxy|qvxy|tvxy|swxy|twxy|vwxy', 'pq|qr|ps|qs|rs|t|v|pw|qw|rw|sw|qx|sx|wx', 'pqs|qrs|qt|psv|qusv|rusv|ptv|rutv|stv|pqw|qrw|psw|qsw|rsw|ptw|rutw|stw|pvw|qvw|ruvw|svw|px|rx|sx|tx|qvx|vwx|y'),
    (sink,(2, 0, 1, 1)): ('p|q|r|s|t|w|x', 'pq|r|u|ps|qs|pt|qt|st|pw|qw|sw|qx|sx|tx|wx', 'pqr|pqu|qru|pqs|prs|pus|qus|rus|qt|rt|put|ust|v|pqw|qrw|quw|psw|qsw|rsw|usw|tw|qrx|qux|qsx|rsx|usx|utx|qwx|swx', 'pqsv|prsv|pusv|qusv|rusv|pqtv|prtv|qrtv|putv|qutv|rutv|qstv|rstv|ustv|prw|puw|ruw|pqsw|qusw|pqtw|qrtw|qutw|qstw|rstw|ustw|pqvw|qrvw|quvw|qsvw|rsvw|usvw|px|rux|qusx|qtx|stx|qrvx|quvx|qsvx|rsvx|usvx|utvx|uwx|qvwx|svwx|y'),
    (sink,(2, 0, 2, 1)): ('p|q|r|s|t|w|x', 'pq|r|u|ps|qs|pt|qt|st|pw|qw|sw|qx|sx|tx|wx', 'pqr|pqu|qru|pqs|prs|pus|qus|rus|qt|rt|put|ust|v|pqw|qrw|quw|psw|qsw|rsw|usw|tw|qrx|qux|qsx|rsx|usx|utx|qwx|swx', 'pqsv|prsv|pusv|qusv|rusv|pqtv|prtv|qrtv|putv|qutv|rutv|qstv|rstv|ustv|prw|puw|ruw|pqsw|qusw|pqtw|qrtw|qutw|qstw|rstw|ustw|pqvw|qrvw|quvw|qsvw|rsvw|usvw|px|rux|qusx|qtx|stx|qrvx|quvx|qsvx|rsvx|usvx|utvx|uwx|qvwx|svwx|y'),
    (sink,(2, 1, 0, 0)): ('p|q|r|s|t|w|x', 'pr|u|qrt|rst|pqv|qrv|qsv|rsv|pqsw|pqtw|rtw|qstw|rvw|pqsx|pqtx|qstx|pswx|ptwx|stwx|pvwx|svwx|pqsy|qrsy|qty|rtvy|qrwy|pswy|qswy|rswy|twy|pvwy|qvwy|svwy|rxy|qsxy|qvxy|swxy|vwxy', 'pq|qr|ps|qs|rs|t|v|pw|qw|rw|sw|qx|sx|wx', 'pqs|qrs|qt|psv|qusv|rusv|ptv|rtv|stv|pqw|qrw|psw|qsw|rsw|tw|pvw|qvw|ruvw|svw|px|rx|sx|qvx|vwx|y'),
    (sink,(2, 2, 0, 0)): ('p|q|r|s|w|x', 'pr|u|qrt|rst|pqv|qrv|qsv|rsv|pqsw|qtw|rtw|qvw|rvw|pqsx|qtx|rtx|qvx|pswx|twx|vwx|pqsy|qrsy|pqty|qsty|qrwy|pswy|qswy|rswy|ptwy|stwy|pvwy|svwy|rxy|qsxy|swxy', 'pq|qr|ps|qs|rs|t|v|pw|qw|rw|sw|qx|sx|wx', 'pqs|qrs|qt|psv|qusv|rusv|tv|pqw|qrw|psw|qsw|rsw|tw|pvw|quvw|ruvw|svw|px|rx|sx|tx|quvx|uvwx|y'),
    (sink,(3, 0, 0, 0)): ('p|q|s|t|w|x', 'u|pqv|rv|qsv|pqsw|rsw|pqtw|rtw|qstw|pqsx|rsx|pqtx|rtx|qstx|svx|ptvx|pswx|ptwx|stwx|pvwx|pqsy|prsy|qrsy|qty|prty|rsty|psvy|ptvy|stvy|pswy|qswy|ptwy|stwy|pvwy|qvwy|svwy|qsxy|qvxy|tvxy|swxy|twxy|vwxy', 'pq|r|ps|qs|t|v|pw|qw|sw|qx|sx|wx', 'pqs|prs|qrs|qt|prt|rst|psv|qusv|ptv|stv|pqw|prw|qrw|psw|qsw|rsw|ptw|stw|pvw|qvw|svw|px|qrx|sx|tx|qvx|rwx|vwx|y'),
    (sink,(3, 0, 1, 0)): ('p|q|s|t|w|x', 'u|pqv|rv|qsv|pqsw|rsw|pqtw|rtw|qstw|pqsx|rsx|pqtx|rtx|qstx|svx|ptvx|pswx|ptwx|stwx|pvwx|pqsy|prsy|qrsy|qty|prty|rsty|psvy|ptvy|stvy|pswy|qswy|ptwy|stwy|pvwy|qvwy|svwy|qsxy|qvxy|tvxy|swxy|twxy|vwxy', 'pq|r|ps|qs|t|v|pw|qw|sw|qx|sx|wx', 'pqs|prs|qrs|qt|prt|rst|psv|qusv|ptv|stv|pqw|prw|qrw|psw|qsw|rsw|ptw|stw|pvw|qvw|svw|px|qrx|sx|tx|qvx|rwx|vwx|y'),
    (sink,(3, 0, 2, 1)): ('p|q|s|t|w|x', 'pq|r|u|ps|qs|pt|qt|st|pw|qw|sw|qx|sx|tx|wx', 'pqu|ru|pqs|rs|pus|qus|qt|rt|put|ust|v|pqw|rw|quw|psw|qsw|usw|tw|qux|qsx|usx|utx|qwx|swx', 'pqsv|prsv|qrsv|pusv|qusv|pqtv|prtv|qrtv|putv|qutv|qstv|rstv|ustv|puw|qruw|pqsw|rsw|qusw|pqtw|prtw|qrtw|qutw|qstw|ustw|pqvw|prvw|qrvw|quvw|qsvw|usvw|px|qrx|rsx|qusx|qtx|rtx|stx|quvx|qsvx|usvx|utvx|rwx|uwx|qvwx|svwx|y'),
    (sink,(3, 1, 0, 0)): ('p|q|s|t|w|x', 'u|pqv|rv|qsv|pqsw|rsw|pqtw|rtw|qstw|pqsx|rsx|pqtx|rtx|qstx|pswx|ptwx|stwx|pvwx|svwx|pqsy|prsy|qrsy|qty|prty|rsty|pswy|qswy|twy|pvwy|qvwy|svwy|qsxy|qvxy|swxy|vwxy', 'pq|r|ps|qs|t|v|pw|qw|sw|qx|sx|wx', 'pqs|prs|qrs|qt|prt|rst|psv|qusv|ptv|stv|pqw|prw|qrw|psw|qsw|rsw|tw|pvw|qvw|svw|px|qrx|sx|qvx|rwx|vwx|y'),
    (sink,(3, 1, 1, 0)): ('p|q|s|t|w|x', 'u|pqv|rv|qsv|pqsw|rsw|pqtw|rtw|qstw|pqsx|rsx|pqtx|rtx|qstx|pswx|ptwx|stwx|pvwx|svwx|pqsy|prsy|qrsy|qty|prty|rsty|pswy|qswy|twy|pvwy|qvwy|svwy|qsxy|qvxy|swxy|vwxy', 'pq|r|ps|qs|t|v|pw|qw|sw|qx|sx|wx', 'pqs|prs|qrs|qt|prt|rst|psv|qusv|ptv|stv|pqw|prw|qrw|psw|qsw|rsw|tw|pvw|qvw|svw|px|qrx|sx|qvx|rwx|vwx|y'),
    (sink,(3, 2, 0, 0)): ('p|q|s|w|x', 'u|pqv|rv|qsv|pqsw|rsw|qtw|rtw|qvw|pqsx|rsx|qtx|rtx|qvx|pswx|twx|vwx|pqsy|prsy|qrsy|pqty|rty|qsty|pswy|qswy|ptwy|stwy|pvwy|svwy|qsxy|swxy', 'pq|r|ps|qs|t|v|pw|qw|sw|qx|sx|wx', 'pqs|prs|qrs|qt|rt|psv|qusv|tv|pqw|prw|qrw|psw|qsw|rsw|tw|pvw|quvw|svw|px|qrx|sx|tx|quvx|rwx|uvwx|y'),
    (sink,(3, 2, 1, 0)): ('p|q|s|w|x', 'u|pqv|rv|qsv|pqsw|rsw|qtw|rtw|qvw|pqsx|rsx|qtx|rtx|qvx|pswx|twx|vwx|pqsy|prsy|qrsy|pqty|rty|qsty|pswy|qswy|ptwy|stwy|pvwy|svwy|qsxy|swxy', 'pq|r|ps|qs|t|v|pw|qw|sw|qx|sx|wx', 'pqs|prs|qrs|qt|rt|psv|qusv|tv|pqw|prw|qrw|psw|qsw|rsw|tw|pvw|quvw|svw|px|qrx|sx|tx|quvx|rwx|uvwx|y'),
    (sink,(4, 0, 0, 0)): ('p|q|r|s|t|w|x', 'pr|u|pqt|pqv|qrv|qsv|rsv|qtv|rtv|pqsw|qvw|rvw|pqsx|rsx|qstx|rvx|rwx|qswx|qtwx|pqsy|qrsy|psty|qsty|rsty|psvy|stvy|qrwy|pswy|qswy|rswy|ptwy|qtwy|rtwy|pvwy|svwy|tvwy|psxy|ptxy|stxy|pvxy|svxy|tvxy|swxy|twxy|vwxy', 'pq|qr|ps|qs|rs|t|v|pw|qw|rw|sw|px|rx|sx|wx', 'pqs|qrs|pst|qst|rst|psv|qusv|rusv|stv|pqw|qrw|psw|qsw|rsw|ptw|qtw|rtw|pvw|quvw|ruvw|svw|tvw|qx|sx|tx|pvx|ruvx|vwx|y'),
    (sink,(4, 0, 1, 1)): ('p|q|r|s|t|w|x', 'pq|r|u|ps|qs|qt|st|pw|qw|sw|tw|x', 'pqr|pqu|qru|pqs|prs|pus|qus|rus|pt|qt|rt|ust|v|pqw|qrw|quw|psw|qsw|rsw|usw|utw|pqx|psx|tx|qwx|swx|quxy|usxy', 'pqst|prst|pust|qust|rust|pqsv|prsv|pusv|qusv|rusv|qstv|rstv|ustv|prw|puw|ruw|pqsw|qusw|pqtw|qutw|pqvw|qrvw|quvw|qsvw|rsvw|usvw|qtvw|rtvw|utvw|rx|ux|qsx|qtx|pqvx|qvwx|y'),
    (sink,(4, 0, 2, 1)): ('p|q|r|s|t|w', 'pq|r|u|ps|qs|qt|st|pw|qw|sw|tw|x', 'pqr|pqu|qru|pqs|prs|pus|qus|rus|pt|qt|rt|ust|v|pqw|qrw|quw|psw|qsw|rsw|usw|utw|pqx|qrx|psx|qsx|rsx|stx|qwx|swx|twx', 'pqst|prst|pust|qust|rust|pqsv|prsv|pusv|qusv|rusv|qstv|rstv|ustv|prw|puw|ruw|pqsw|qusw|pqtw|qutw|pqvw|qrvw|quvw|qsvw|rsvw|usvw|qtvw|rtvw|utvw|rx|ux|qsx|qtx|pqvx|qvwx|y'),
    (sink,(4, 1, 0, 0)): ('p|q|r|s|t|w|x', 'pr|u|pqt|pqv|qrv|qsv|rsv|qtv|rtv|pqsw|qvw|rvw|pqsx|rsx|qstx|rvx|rwx|qswx|qtwx|pqsy|qrsy|psty|qsty|rsty|psvy|stvy|qrwy|pswy|qswy|rswy|ptwy|qtwy|rtwy|pvwy|svwy|tvwy|psxy|ptxy|stxy|pvxy|svxy|tvxy|swxy|twxy|vwxy', 'pq|qr|ps|qs|rs|t|v|pw|qw|rw|sw|px|rx|sx|wx', 'pqs|qrs|pst|qst|rst|psv|qusv|rusv|stv|pqw|qrw|psw|qsw|rsw|ptw|qtw|rtw|pvw|quvw|ruvw|svw|tvw|qx|sx|tx|pvx|ruvx|vwx|y'),
    (sink,(4, 1, 1, 1)): ('p|q|r|s|t|w|x', 'pq|r|u|ps|qs|qt|st|pw|qw|sw|tw|x', 'pqr|pqu|qru|pqs|prs|pus|qus|rus|pt|qt|rt|ust|v|pqw|qrw|quw|psw|qsw|rsw|usw|utw|pqx|psx|tx|qwx|swx|quxy|usxy', 'pqst|prst|pust|qust|rust|pqsv|prsv|pusv|qusv|rusv|qstv|rstv|ustv|prw|puw|ruw|pqsw|qusw|pqtw|qutw|pqvw|qrvw|quvw|qsvw|rsvw|usvw|qtvw|rtvw|utvw|rx|ux|qsx|qtx|pqvx|qvwx|y'),
    (sink,(4, 1, 2, 1)): ('p|q|r|s|t|w', 'pq|r|u|ps|qs|qt|st|pw|qw|sw|tw|x', 'pqr|pqu|qru|pqs|prs|pus|qus|rus|pt|qt|rt|ust|v|pqw|qrw|quw|psw|qsw|rsw|usw|utw|pqx|qrx|psx|qsx|rsx|stx|qwx|swx|twx', 'pqst|prst|pust|qust|rust|pqsv|prsv|pusv|qusv|rusv|qstv|rstv|ustv|prw|puw|ruw|pqsw|qusw|pqtw|qutw|pqvw|qrvw|quvw|qsvw|rsvw|usvw|qtvw|rtvw|utvw|rx|ux|qsx|qtx|pqvx|qvwx|y'),
    (sink,(4, 2, 0, 0)): ('p|q|r|s|t|w|x', 'pr|u|pqt|pqv|qrv|qsv|rsv|qtv|rtv|pqsw|qvw|rvw|pqsx|rsx|qstx|rvx|rwx|qswx|qtwx|pqsy|qrsy|qsty|rsty|qrwy|pswy|qswy|rswy|ptwy|qtwy|rtwy|pvwy|svwy|tvwy|psxy|ptxy|stxy|pvxy|svxy|tvxy|swxy|twxy|vwxy', 'pq|qr|ps|qs|rs|t|v|pw|qw|rw|sw|px|rx|sx|wx', 'pqs|qrs|pst|qst|rst|psv|qusv|rusv|stv|pqw|qrw|psw|qsw|rsw|ptw|qtw|rtw|pvw|quvw|ruvw|svw|tvw|qx|sx|tx|pvx|ruvx|vwx|y'),
    (sink,(5, 0, 0, 0)): ('p|q|s|t|w|x', 'u|pqt|rt|pqv|rv|qsv|qtv|pqsw|rsw|qvw|pqsx|rsx|qstx|qswx|qtwx|pqsy|prsy|qrsy|psty|qsty|psvy|stvy|pswy|qswy|ptwy|qtwy|pvwy|svwy|tvwy|psxy|ptxy|stxy|pvxy|svxy|tvxy|swxy|twxy|vwxy', 'pq|r|ps|qs|t|v|pw|qw|sw|px|sx|wx', 'pqs|prs|qrs|pst|qst|rst|psv|qusv|stv|pqw|prw|qrw|psw|qsw|rsw|ptw|qtw|rtw|pvw|quvw|svw|tvw|qx|prx|sx|tx|pvx|rwx|vwx|y'),
    (sink,(5, 0, 1, 0)): ('p|q|s|t|w', 'u|pqt|rt|pqv|rv|qsv|qtv|pqsw|rsw|qvw|qsx|prsx|qtx|qvx|pqsy|prsy|qrsy|psty|qsty|psvy|stvy|pswy|qswy|ptwy|qtwy|pvwy|svwy|tvwy|psxy|txy|vxy|swxy', 'pq|r|ps|qs|t|v|pw|qw|sw|x', 'pqs|prs|qrs|pst|qst|rst|psv|qusv|stv|pqw|prw|qrw|psw|qsw|rsw|ptw|qtw|rtw|pvw|quvw|svw|tvw|qx|rx|sx|tx|vx|y'),
    (sink,(5, 0, 2, 1)): ('p|q|s|t|w', 'pq|r|u|ps|qs|qt|st|pw|qw|sw|tw|x', 'pqu|ru|pqs|rs|pus|qus|pt|qt|rt|ust|v|pqw|rw|quw|psw|qsw|usw|utw|pqx|rx|psx|qsx|stx|qwx|swx|twx', 'pqst|rst|pust|qust|pqsv|prsv|qrsv|pusv|qusv|qstv|ustv|puw|qruw|pqsw|rsw|qusw|pqtw|rtw|qutw|pqvw|prvw|qrvw|quvw|qsvw|usvw|qtvw|utvw|ux|qsx|rsx|qtx|rtx|pqvx|rvx|qvwx|y'),
    (sink,(5, 1, 0, 0)): ('p|q|s|t|w|x', 'u|pqt|rt|pqv|rv|qsv|qtv|pqsw|rsw|qvw|pqsx|rsx|qstx|qswx|qtwx|pqsy|prsy|qrsy|psty|qsty|psvy|stvy|pswy|qswy|ptwy|qtwy|pvwy|svwy|tvwy|psxy|ptxy|stxy|pvxy|svxy|tvxy|swxy|twxy|vwxy', 'pq|r|ps|qs|t|v|pw|qw|sw|px|sx|wx', 'pqs|prs|qrs|pst|qst|rst|psv|qusv|stv|pqw|prw|qrw|psw|qsw|rsw|ptw|qtw|rtw|pvw|quvw|svw|tvw|qx|prx|sx|tx|pvx|rwx|vwx|y'),
    (sink,(5, 1, 1, 0)): ('p|q|s|t|w', 'u|pqt|rt|pqv|rv|qsv|qtv|pqsw|rsw|qvw|qsx|prsx|qtx|qvx|pqsy|prsy|qrsy|psty|qsty|psvy|stvy|pswy|qswy|ptwy|qtwy|pvwy|svwy|tvwy|psxy|txy|vxy|swxy', 'pq|r|ps|qs|t|v|pw|qw|sw|x', 'pqs|prs|qrs|pst|qst|rst|psv|qusv|stv|pqw|prw|qrw|psw|qsw|rsw|ptw|qtw|rtw|pvw|quvw|svw|tvw|qx|rx|sx|tx|vx|y'),
    (sink,(5, 1, 2, 1)): ('p|q|s|t|w', 'pq|r|u|ps|qs|qt|st|pw|qw|sw|tw|x', 'pqu|ru|pqs|rs|pus|qus|pt|qt|rt|ust|v|pqw|rw|quw|psw|qsw|usw|utw|pqx|rx|psx|qsx|stx|qwx|swx|twx', 'pqst|rst|pust|qust|pqsv|prsv|qrsv|pusv|qusv|qstv|ustv|puw|qruw|pqsw|rsw|qusw|pqtw|rtw|qutw|pqvw|prvw|qrvw|quvw|qsvw|usvw|qtvw|utvw|ux|qsx|rsx|qtx|rtx|pqvx|rvx|qvwx|y'),
    (sink,(5, 2, 0, 0)): ('p|q|s|t|w|x', 'u|pqt|rt|pqv|rv|qsv|qtv|pqsw|rsw|qvw|pqsx|rsx|qstx|qswx|qtwx|pqsy|prsy|qrsy|qsty|pswy|qswy|ptwy|qtwy|pvwy|svwy|tvwy|psxy|ptxy|stxy|pvxy|svxy|tvxy|swxy|twxy|vwxy', 'pq|r|ps|qs|t|v|pw|qw|sw|px|sx|wx', 'pqs|prs|qrs|pst|qst|rst|psv|qusv|stv|pqw|prw|qrw|psw|qsw|rsw|ptw|qtw|rtw|pvw|quvw|svw|tvw|qx|prx|sx|tx|pvx|rwx|vwx|y'),
    (sink,(5, 2, 1, 0)): ('p|q|s|t|w', 'u|pqt|rt|pqv|rv|qsv|qtv|pqsw|rsw|qvw|qsx|prsx|qtx|qvx|pqsy|prsy|qrsy|qsty|pswy|qswy|ptwy|qtwy|pvwy|svwy|tvwy|psxy|txy|vxy|swxy', 'pq|r|ps|qs|t|v|pw|qw|sw|x', 'pqs|prs|qrs|pst|qst|rst|psv|qusv|stv|pqw|prw|qrw|psw|qsw|rsw|ptw|qtw|rtw|pvw|quvw|svw|tvw|qx|rx|sx|tx|vx|y'),
    (sink,(6, 0, 0, 0)): ('p|q|r|s|t|w|x', 'pr|u|rt|pqv|qrv|qsv|rsv|pqsw|pqtw|qstw|rvw|pqsx|rsx|qtx|rvx|rwx|qswx|qvwx|pqsy|qrsy|qty|psvy|ptvy|stvy|qrwy|pswy|qswy|rswy|ptwy|stwy|pvwy|qvwy|svwy|psxy|txy|pvxy|svxy|swxy|vwxy', 'pq|qr|ps|qs|rs|t|v|pw|qw|rw|sw|px|rx|sx|wx', 'pqs|qrs|qt|psv|qusv|rusv|ptv|rutv|stv|pqw|qrw|psw|qsw|rsw|ptw|rutw|stw|pvw|qvw|ruvw|svw|qx|sx|tx|pvx|ruvx|vwx|y'),
    (sink,(6, 0, 1, 1)): ('p|q|r|s|t|w|x', 'pq|r|u|ps|qs|pt|qt|st|pw|qw|sw|x', 'pqr|pqu|qru|pqs|prs|pus|qus|rus|qt|rt|put|ust|v|pqw|qrw|quw|psw|qsw|rsw|usw|tw|pqx|psx|tx|qwx|swx|quxy|usxy', 'pqsv|prsv|pusv|qusv|rusv|pqtv|prtv|qrtv|putv|qutv|rutv|qstv|rstv|ustv|prw|puw|ruw|pqsw|qusw|pqtw|qrtw|qutw|qstw|rstw|ustw|pqvw|qrvw|quvw|qsvw|rsvw|usvw|rx|ux|qsx|qtx|pqvx|qvwx|y'),
    (sink,(6, 0, 2, 1)): ('p|q|r|s|t|w', 'pq|r|u|ps|qs|pt|qt|st|pw|qw|sw|x', 'pqr|pqu|qru|pqs|prs|pus|qus|rus|qt|rt|put|ust|v|pqw|qrw|quw|psw|qsw|rsw|usw|tw|pqx|qrx|psx|qsx|rsx|ptx|stx|qwx|swx', 'pqsv|prsv|pusv|qusv|rusv|pqtv|prtv|qrtv|putv|qutv|rutv|qstv|rstv|ustv|prw|puw|ruw|pqsw|qusw|pqtw|qrtw|qutw|qstw|rstw|ustw|pqvw|qrvw|quvw|qsvw|rsvw|usvw|rx|ux|qsx|qtx|pqvx|qvwx|y'),
    (sink,(6, 1, 0, 0)): ('p|q|r|s|t|w|x', 'pr|u|rt|pqv|qrv|qsv|rsv|pqsw|qtw|qvw|rvw|pqsx|rsx|pqtx|qstx|rvx|rwx|qswx|pqsy|qrsy|pqty|qsty|psvy|ptvy|stvy|qrwy|pswy|qswy|rswy|twy|pvwy|svwy|psxy|ptxy|stxy|pvxy|svxy|swxy|vwxy', 'pq|qr|ps|qs|rs|t|v|pw|qw|rw|sw|px|rx|sx|wx', 'pqs|qrs|qt|psv|qusv|rusv|ptv|rutv|stv|pqw|qrw|psw|qsw|rsw|tw|pvw|quvw|ruvw|svw|qx|sx|ptx|rutx|pvx|ruvx|vwx|y'),
    (sink,(6, 1, 1, 1)): ('p|q|r|s|t|w|x', 'pq|r|u|ps|qs|t|pw|qw|sw|x', 'pqr|pqu|qru|pqs|prs|pus|qus|rus|qt|rt|ut|v|pqw|qrw|quw|psw|qsw|rsw|usw|tw|pqx|psx|tx|qwx|swx|quxy|usxy', 'pqsv|prsv|pusv|qusv|rusv|pqtv|rtv|utv|qstv|prw|puw|ruw|pqsw|qusw|qtw|rtw|utw|pqvw|qrvw|quvw|qsvw|rsvw|usvw|rx|ux|qsx|pqtx|pqvx|qvwx|y'),
    (sink,(6, 1, 2, 1)): ('p|q|r|s|w', 'pq|r|u|ps|qs|t|pw|qw|sw|x', 'pqr|pqu|qru|pqs|prs|pus|qus|rus|qt|rt|ut|v|pqw|qrw|quw|psw|qsw|rsw|usw|tw|pqx|qrx|psx|qsx|rsx|tx|qwx|swx', 'pqsv|prsv|pusv|qusv|rusv|pqtv|rtv|utv|qstv|prw|puw|ruw|pqsw|qusw|qtw|rtw|utw|pqvw|qrvw|quvw|qsvw|rsvw|usvw|rx|ux|qsx|pqtx|pqvx|qvwx|y'),
    (sink,(6, 2, 0, 0)): ('p|q|r|s|w|x', 'pr|u|qrt|rst|pqv|qrv|qsv|rsv|pqsw|qtw|rtw|qvw|rvw|pqsx|rsx|pqtx|rtx|qstx|rvx|rwx|qswx|pqsy|qrsy|pqty|qsty|qrwy|pswy|qswy|rswy|ptwy|stwy|pvwy|svwy|psxy|ptxy|stxy|pvxy|svxy|swxy|twxy|vwxy', 'pq|qr|ps|qs|rs|t|v|pw|qw|rw|sw|px|rx|sx|wx', 'pqs|qrs|qt|psv|qusv|rusv|tv|pqw|qrw|psw|qsw|rsw|tw|pvw|quvw|ruvw|svw|qx|sx|tx|pvx|ruvx|vwx|y'),
    (sink,(7, 0, 0, 0)): ('p|q|s|t|w|x', 'u|pqv|rv|qsv|pqsw|rsw|pqtw|rtw|qstw|pqsx|rsx|qtx|rtx|qswx|qvwx|pqsy|prsy|qrsy|qty|prty|rsty|psvy|ptvy|stvy|pswy|qswy|ptwy|stwy|pvwy|qvwy|svwy|psxy|txy|pvxy|svxy|swxy|vwxy', 'pq|r|ps|qs|t|v|pw|qw|sw|px|sx|wx', 'pqs|prs|qrs|qt|prt|rst|psv|qusv|ptv|stv|pqw|prw|qrw|psw|qsw|rsw|ptw|stw|pvw|qvw|svw|qx|prx|sx|tx|pvx|rwx|vwx|y'),
    (sink,(7, 0, 1, 0)): ('p|q|s|t|w', 'u|pqv|rv|qsv|pqsw|rsw|pqtw|rtw|qstw|qsx|prsx|qtx|prtx|rstx|qvx|pqsy|prsy|qrsy|qty|prty|rsty|psvy|ptvy|stvy|pswy|qswy|ptwy|stwy|pvwy|qvwy|svwy|psxy|ptxy|stxy|vxy|swxy|twxy', 'pq|r|ps|qs|t|v|pw|qw|sw|x', 'pqs|prs|qrs|qt|prt|rst|psv|qusv|ptv|stv|pqw|prw|qrw|psw|qsw|rsw|ptw|stw|pvw|qvw|svw|qx|rx|sx|tx|vx|y'),
    (sink,(7, 0, 2, 1)): ('p|q|s|t|w', 'pq|r|u|ps|qs|pt|qt|st|pw|qw|sw|x', 'pqu|ru|pqs|rs|pus|qus|qt|rt|put|ust|v|pqw|rw|quw|psw|qsw|usw|tw|pqx|rx|psx|qsx|ptx|stx|qwx|swx', 'pqsv|prsv|qrsv|pusv|qusv|pqtv|prtv|qrtv|putv|qutv|qstv|rstv|ustv|puw|qruw|pqsw|rsw|qusw|pqtw|prtw|qrtw|qutw|qstw|ustw|pqvw|prvw|qrvw|quvw|qsvw|usvw|ux|qsx|rsx|qtx|rtx|pqvx|rvx|qvwx|y'),
    (sink,(7, 1, 0, 0)): ('p|q|s|t|w|x', 'u|pqv|rv|qsv|pqsw|rsw|qtw|rtw|qvw|pqsx|rsx|pqtx|rtx|qstx|qswx|pqsy|prsy|qrsy|pqty|prty|qrty|qsty|rsty|psvy|ptvy|stvy|pswy|qswy|twy|pvwy|svwy|psxy|ptxy|stxy|pvxy|svxy|swxy|vwxy', 'pq|r|ps|qs|t|v|pw|qw|sw|px|sx|wx', 'pqs|prs|qrs|qt|prt|rst|psv|qusv|ptv|stv|pqw|prw|qrw|psw|qsw|rsw|tw|pvw|quvw|svw|qx|prx|sx|ptx|pvx|rwx|vwx|y'),
    (sink,(7, 1, 1, 0)): ('p|q|s|w', 'u|pqv|rv|qsv|qtv|pqsw|rsw|qtw|rtw|qvw|qsx|prsx|qtx|rtx|qvx|pqsy|prsy|qrsy|qty|rty|psvy|tvy|pswy|qswy|twy|pvwy|svwy|psxy|txy|vxy|swxy', 'pq|r|ps|qs|t|v|pw|qw|sw|x', 'pqs|prs|qrs|qt|rt|psv|qusv|tv|pqw|prw|qrw|psw|qsw|rsw|tw|pvw|quvw|svw|qx|rx|sx|tx|vx|y'),
    (sink,(7, 1, 2, 1)): ('p|q|s|w', 'pq|r|u|ps|qs|t|pw|qw|sw|x', 'pqu|ru|pqs|rs|pus|qus|qt|rt|ut|v|pqw|rw|quw|psw|qsw|usw|tw|pqx|rx|psx|qsx|tx|qwx|swx', 'pqsv|prsv|qrsv|pusv|qusv|pqtv|rtv|utv|qstv|puw|qruw|pqsw|rsw|qusw|qtw|rtw|utw|pqvw|prvw|qrvw|quvw|qsvw|usvw|ux|qsx|rsx|pqtx|rtx|pqvx|rvx|qvwx|y'),
    (sink,(7, 2, 0, 0)): ('p|q|s|w|x', 'u|pqv|rv|qsv|pqsw|rsw|qtw|rtw|qvw|pqsx|rsx|pqtx|rtx|qstx|qswx|pqsy|prsy|qrsy|pqty|rty|qsty|pswy|qswy|ptwy|stwy|pvwy|svwy|psxy|ptxy|stxy|pvxy|svxy|swxy|twxy|vwxy', 'pq|r|ps|qs|t|v|pw|qw|sw|px|sx|wx', 'pqs|prs|qrs|qt|rt|psv|qusv|tv|pqw|prw|qrw|psw|qsw|rsw|tw|pvw|quvw|svw|qx|prx|sx|tx|pvx|rwx|vwx|y'),
    (sink,(7, 2, 1, 0)): ('p|q|s|w', 'u|pqv|rv|qsv|pqsw|rsw|qtw|rtw|qvw|qsx|prsx|qtx|rtx|qvx|pqsy|prsy|qrsy|pqty|rty|qsty|pswy|qswy|ptwy|stwy|pvwy|svwy|psxy|txy|vxy|swxy', 'pq|r|ps|qs|t|v|pw|qw|sw|x', 'pqs|prs|qrs|qt|rt|psv|qusv|tv|pqw|prw|qrw|psw|qsw|rsw|tw|pvw|quvw|svw|qx|rx|sx|tx|vx|y'),
}
def layer_table(key):
    out=[0]*1024
    for i,formula in enumerate(layers[key]):
        for word in formula.split("|"):
            out[sum(1<<names.index(x) for x in word)] |= 1<<i
    for j in range(10):
        for s in range(1024):
            if s>>j&1:out[s]|=out[s^(1<<j)]
    return out


def verify(mode):
    cases=list(configs(mode))
    assert set(cases)==set(key for m,key in layers if m is mode)
    for key in cases:
        X,caps=data(mode,*key)
        source,miss,need,targets=zip(*X)
        def can(j,s,k):
            if need[j]&~k:return False
            return all(s>>z&1 or can(z,s,k) for z in targets[j])

        out=layer_table((mode,key))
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

    print(mode.__name__,len(cases),'cases,',len(cases)*1024,'masks,',len(cases)*16384,'pointwise checks passed.')
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run Python with assertions enabled")
    verify(source)
    verify(sink)
