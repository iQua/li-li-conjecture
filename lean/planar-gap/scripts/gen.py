"""Writes PlanarGap/Data.lean. Nothing in this script is trusted: Lean checks every table."""
from collections import defaultdict, Counter
from fractions import Fraction as F
from math import lcm
import sys
FANS=(1,2,3)
nxt=lambda i:i%3+1
swap=dict(A='B',B='A',C='D',D='C',L='R',R='L',U='Y',Y='U',V='V')
mirror=lambda v: v if v in('O','Z') else swap[v[0]]+v[1:]
V=['O','Z']+[f'{x}{i}' for i in FANS for x in 'UVYABCDLR']
vi={v:k for k,v in enumerate(V)}
E=[];cap=[]
for i in FANS:
    for a,b,c in [('A','Z',5),('A','U',1),('A','V',1),('B','Z',5),('B','V',1),('B','Y',1),('C','U',1),('C','V',7),('D','V',7),('D','Y',1),
                  ('L','Z',2),('L','U',2),('R','Z',2),('R','Y',2),('U','O',4),('V','O',17),('Y','O',4)]:
        E.append((f'{a}{i}',b if b in'OZ' else f'{b}{i}'));cap.append(c)
E.append(('O','Z'));cap.append(38)
ei={}
for k,(a,b) in enumerate(E): ei[a,b]=k;ei[b,a]=k
adj=defaultdict(list)
for a,b in E: adj[a].append(b);adj[b].append(a)
assert len(V)==29 and len(E)==52 and sum(cap)==227
# sessions
names=[];sess={}
def add(n,s,t): names.append(n);sess[n]=(s,t)
for i in FANS:
    for m,s,t in [('xA','A','Y'),('xB','B','U'),('vL','L','V'),('vR','R','V'),('vC','C','R'),('vD','D','L')]: add(f'{m}{i}',f'{s}{i}',f'{t}{i}')
for i in FANS:
    for j in FANS:
        if j!=i:
            for S in 'ABL': add(f'p{S}{i},{j}',f'{S}{i}',f'C{j}')
            for S in 'ABR': add(f'q{S}{i},{j}',f'{S}{i}',f'D{j}')
for i in FANS: add(f'pC{i}',f'C{i}',f'A{nxt(i)}')
for i in FANS: add(f'qD{i}',f'D{i}',f'B{nxt(i)}')
assert len(names)==60
mi={n:k for k,n in enumerate(names)}
# exchanged sessions: local session k (0..11, fans 1 and 2) goes to the other fan
exch=[]
for k in range(12):
    s,t=sess[names[k]]; exch.append((s,t[0]+str(3-int(t[1:]))))
def bfs(s):
    d={s:0};q=[s]
    for u in q:
        for v in adj[u]:
            if v not in d:d[v]=d[u]+1;q.append(v)
    return d
dist={v:bfs(v) for v in V}
assert sum(dist[s][t] for s,t in sess.values())==228
# ---------------- code ----------------
class Sym(dict):
    def __add__(s,o):
        r=Sym(s)
        for k,v in o.items():
            r[k]=r.get(k,0)+v
            if r[k]==0:del r[k]
        return r
    def __neg__(s):return Sym({k:-v for k,v in s.items()})
    def __sub__(s,o):return s+(-o)
M={m:Sym({m:1}) for m in names}
T=[]  # dict(edge,tx,rx,stage,vec,cert)
def send(u,v,x,cert,st):
    T.append(dict(e=ei[u,v],tx=u,rx=v,st=st,vec=x,cert=cert)); return len(T)-1
def own(x): return [(('m',m),c) for m,c in x.items()]
def solve(x,gens):
    """integer combination of gens [(label,vec)] equal to x"""
    rows=[(dict(g),Counter({l:1})) for l,g in gens if g]; x=dict(x); res=Counter()
    while x:
        k=min(x); piv=[r for r in rows if k in r[0]]
        assert piv,'not in span'
        while len(piv)>1:
            piv.sort(key=lambda r:(abs(r[0][k]),len(r[1]))); p=piv[0]
            for r in piv[1:]:
                f=r[0][k]//p[0][k]
                for c,v in p[0].items():
                    r[0][c]=r[0].get(c,0)-f*v
                    if r[0][c]==0:del r[0][c]
                for c,v in p[1].items():
                    r[1][c]-=f*v
                    if r[1][c]==0:del r[1][c]
            piv=[r for r in piv if k in r[0]]
        p=piv[0]; assert x[k]%p[0][k]==0
        f=x[k]//p[0][k]
        for c,v in p[0].items():
            x[c]=x.get(c,0)-f*v
            if x[c]==0:del x[c]
        for c,v in p[1].items():
            res[c]+=f*v
            if res[c]==0:del res[c]
        rows=[r for r in rows if r is not p]
    return list(res.items())
pl={};ql={}
for i in FANS:
    js=[j for j in FANS if j!=i]
    for S in 'ABL':
        l={j:M[f'p{S}{i},{j}'] for j in js};l[i]=-(l[js[0]]+l[js[1]]);pl[S,i]=l
    for S in 'ABR':
        l={j:M[f'q{S}{i},{j}'] for j in js};l[i]=-(l[js[0]]+l[js[1]]);ql[S,i]=l
v={};u={};y={}
for i in FANS:
    v['A',i]=M[f'xA{i}']-ql['A',i][i];v['B',i]=M[f'xB{i}']-pl['B',i][i]
    for S in 'LRCD':v[S,i]=M[f'v{S}{i}']
    u['A',i]=v['A',i]+pl['A',i][i];u['L',i]=v['L',i]+pl['L',i][i];u['C',i]=v['C',i]+M[f'pC{i}']
    y['B',i]=v['B',i]+ql['B',i][i];y['R',i]=v['R',i]+ql['R',i][i];y['D',i]=v['D',i]+M[f'qD{i}']
t1={}
for L,n in((pl,'p'),(ql,'q')):
    for (S,i),l in L.items():
        for j in(1,2):t1[n,S,i,j]=send(f'{S}{i}','Z',l[j],own(l[j]),0)
for i in FANS:
    for S in 'ALC':t1['u',S,i]=send(f'{S}{i}',f'U{i}',u[S,i],own(u[S,i]),0)
    for S in 'ABCD':t1['v',S,i]=send(f'{S}{i}',f'V{i}',v[S,i],own(v[S,i]),0)
    for S in 'BRD':t1['y',S,i]=send(f'{S}{i}',f'Y{i}',y[S,i],own(y[S,i]),0)
def diff(a,b,w): send(w,'O',T[a]['vec']-T[b]['vec'],[(('t',a),1),(('t',b),-1)],1)
for L,n in((pl,'p'),(ql,'q')):
    for (S,i) in L:
        if (S,i)!=('A',1):
            for j in(1,2):diff(t1[n,S,i,j],t1[n,'A',1,j],'Z')
for i in FANS:
    for S in 'LC':diff(t1['u',S,i],t1['u','A',i],f'U{i}')
    for S in 'BCD':diff(t1['v',S,i],t1['v','A',i],f'V{i}')
    for S in 'RD':diff(t1['y',S,i],t1['y','B',i],f'Y{i}')
corr=[]
for i in FANS:
    corr+=[(f'xA{i}',f'Y{i}',y['B',i]),(f'xB{i}',f'U{i}',u['A',i]),(f'vL{i}',f'V{i}',v['A',i]),(f'vR{i}',f'V{i}',v['A',i]),(f'vC{i}',f'Y{i}',v['R',i]),(f'vD{i}',f'U{i}',v['L',i]),
           (f'pC{i}','Z',pl['A',nxt(i)][i]),(f'qD{i}','Z',ql['B',nxt(i)][i])]
    for j in FANS:
        if j!=i:corr+=[(f'p{S}{j},{i}',f'V{i}',M[f'pC{i}']) for S in 'ABL']+[(f'q{S}{j},{i}',f'V{i}',M[f'qD{i}']) for S in 'ABR']
atO=[(('t',k),t['vec']) for k,t in enumerate(T) if t['rx']=='O']
t3={}
for m,w,k in corr:t3[m]=send('O',w,M[m]-k,solve(M[m]-k,atO),2)
for m,w,k in corr:
    if sess[m][1]!=w:send(w,sess[m][1],M[m]-k,[(('t',t3[m]),1)],3)
assert len(T)==227 and Counter(t['e'] for t in T)==Counter({k:c for k,c in enumerate(cap)})
dec=[]
for m in names:
    d=sess[m][1]
    gens=[(('m',n),M[n]) for n in names if sess[n][0]==d]+[(('t',k),t['vec']) for k,t in enumerate(T) if t['rx']==d]
    dec.append(solve(M[m],gens))
def evalc(c):
    r=Sym()
    for g,z in c:
        x=M[g[1]] if g[0]=='m' else T[g[1]]['vec']
        r=r+Sym({k:z*v for k,v in x.items()})
    return r
for t in T:assert evalc(t['cert'])==t['vec']
for m,c in zip(names,dec):assert evalc(c)==M[m]
print('max cert',max(len(t['cert']) for t in T),max(map(len,dec)),'coef',max(abs(z) for t in T for _,z in t['cert']),file=sys.stderr)
# ---------------- routings ----------------
allsess=[sess[n] for n in names]+exch
def demand(th): return [ (1-th if k<12 else F(1)) if k<60 else th for k in range(72)]
def reflect(p):return tuple(mirror(x) for x in p)
def nw(rows,cols):
    """north-west corner: rows [(a,amount)], cols [(b,amount)] -> [(a,b,amount)]"""
    out=[];rows=[[a,x] for a,x in rows if x];cols=[[b,x] for b,x in cols if x];i=j=0
    assert sum(x for _,x in rows)==sum(x for _,x in cols),(rows,cols)
    while i<len(rows):
        q=min(rows[i][1],cols[j][1]);out.append((rows[i][0],cols[j][0],q));rows[i][1]-=q;cols[j][1]-=q
        if rows[i][1]==0:i+=1
        if j<len(cols) and cols[j][1]==0:j+=1
    return out
near={v for v in adj['O']}
def spread_first(rows, cols):
    """At the traffic breakpoint, use each leg for the first residual session.
    This supplies equalities between paths of the same session. The small
    transfers preserve the common denominator of the original routing."""
    if len(cols) <= 1 or len(rows) <= 1:
        return nw(rows, cols)
    unit = F(1, 1368)
    first, volume = rows[0]
    extra = len(cols) - 1
    assert volume > extra * unit and all(y > unit for _, y in cols)
    seed = [(first, leg, unit) for leg, _ in cols[1:]]
    remaining = [(first, volume - extra * unit)] + rows[1:]
    free = cols[:1] + [(leg, y - unit) for leg, y in cols[1:]]
    return seed + nw(remaining, free)

def join(byp,vol,half,c,spread=False):
    """byp: list of (path,amount); vol[k]: total amount of session k; half[f]: list of (route f..O, amount) for the rest"""
    idx={st:k for k,st in enumerate(allsess)}
    parts=[(idx[p[0],p[-1]],p,a) for p,a in byp if a]
    rest=list(vol)
    for k,_,a in parts:rest[k]-=a
    assert all(x>=0 for x in rest)
    first=defaultdict(list);second=defaultdict(list)
    allocate = spread_first if spread else nw
    for f in V:
        if f=='O':continue
        ends=[(k,x) for k in range(72) if rest[k] and f in allsess[k] for x in [rest[k]]]
        if f in near: H=[((f,'O'),sum(x for _,x in ends))]
        else: H=half[f]
        for k,h,a in allocate(ends,H):
            (first if allsess[k][0]==f else second)[k].append((h,a))
    for k in range(72):
        for h1,h2,a in nw(first[k],second[k]): parts.append((k,h1+tuple(reversed(h2))[1:],a))
    if spread:
        # A reserved leg and the greedy completion may use the same path.
        merged = Counter()
        for k, path, amount in parts:
            merged[k, path] += amount
        parts = [(k, path, amount) for (k, path), amount in merged.items()]
    # check
    use=Counter();srv=Counter()
    for k,p,a in parts:
        assert (p[0],p[-1])==allsess[k] and len(set(p))==len(p) and a>0,(k,p)
        srv[k]+=a
        for x,y_ in zip(p,p[1:]):use[ei[x,y_]]+=a
    C=[F(x) for x in cap];C[51]=F(c)
    for e in range(52):assert use[e]<=C[e],(E[e],use[e],C[e])
    for k in range(72):assert srv[k]==vol[k]
    return parts
def bypasses(eps,star=False):
    x,yy,g,z,l=F(1,4)-14*eps,F(1,4)+F(15,2)*eps,4*eps,F(19,2)*eps,2*eps
    om=(1-40*eps)/12;out=[]
    for i in FANS:
        a=f'A{nxt(i)}';sel=star and i in(1,2);bi=f'B{3-i}' if sel else f'B{i}'
        n=lambda s:tuple(c if c=='Z' else c+str(i) for c in s)
        half=[((bi,'Z',f'A{i}',f'U{i}'),yy),(n('BVCU'),g),((a,'Z',f'A{i}',f'V{i}',f'C{i}'),z),((a,'Z',f'L{i}',f'U{i}',f'C{i}'),l)]
        half+=[(n('BVAU'),om-g),(n('LUAV'),om),(n('DVAUL'),om)] if sel else [(n('BVAU'),x)]
        out+=half+[(reflect(p),w) for p,w in half]
    return out
def fill(byp,r,c):
    use=Counter()
    for p,a in byp:
        for x,y_ in zip(p,p[1:]):use[ei[x,y_]]+=a
    return {f:[((f,w,'O'),cap[ei[f,w]]-use[ei[f,w]]) for w in adj[f]] for f in V if f!='O' and f not in near}
def shortest(c,th):
    eps=(39-c)/F(228);r=1-eps;star=th!=0
    b=bypasses(eps,star);return join(b,[r*x for x in demand(th)],fill(b,r,c),c,spread=star),r
R_low,r_low=shortest(F(489,14),F(0));
def prod(rows,cols):
    t=sum(x for _,x in cols)
    return [(a,b,x*y_/t) for a,x in rows if x for b,y_ in cols if y_]
nw_,nw=nw,prod   # the routing at 39 uses all combinations of routes to and from O
R_top,r_top=shortest(F(39),F(0))
nw=nw_
R_star,r_star=shortest(F(38),F(634,681))
assert (r_low,r_top,r_star)==(F(55,56),1,F(227,228))
# c = 0
r0=F(2,5);half={}
for i in FANS:
    h={f'A{i}':[((f'A{i}',f'V{i}','O'),F(1)),((f'A{i}',f'U{i}','O'),F(1)),((f'A{i}','Z',f'L{i}',f'U{i}','O'),F(2,5))],
       f'L{i}':[((f'L{i}',f'U{i}','O'),r0*4)],f'C{i}':[((f'C{i}',f'V{i}','O'),r0*8)]}
    half.update(h);half.update({mirror(f):[(reflect(p),a) for p,a in l] for f,l in h.items()})
nS=Counter()
for s,t in list(sess.values()):nS[s]+=1;nS[t]+=1
assert nS['A1']==6 and nS['C1']==8,(nS['A1'],nS['L1'],nS['C1'])
for i in FANS:
    half[f'L{i}'][0]=(half[f'L{i}'][0][0],r0*nS[f'L{i}']);half[f'R{i}'][0]=(half[f'R{i}'][0][0],r0*nS[f'R{i}'])
R_zero=join([],[r0*x for x in demand(F(0))],half,F(0))
# theta = 1
def exchange():
    r=F(39,40);byp=[];load=Counter()
    for i in(1,2):
        j=3-i
        h=[((f'B{j}','Z',f'A{i}',f'U{i}'),F(3,8)),((f'A{j}','Z',f'A{i}',f'V{i}',f'C{i}'),F(1,8))];byp+=h+[(reflect(p),w) for p,w in h]
    h=[(('B3','V3','A3','U3'),F(11,80)),(('B3','Z','A3','U3'),F(7,20))];byp+=h+[(reflect(p),w) for p,w in h]
    for p,w in byp:
        for a,b in zip(p,p[1:]):load[ei[a,b]]+=w
    out={}
    for i in(1,2):
        out.update({f'A{i}':{'Z':F(4),f'U{i}':F(1,2),f'V{i}':F(17,20)},f'L{i}':{'Z':F(2),f'U{i}':F(19,10)},f'C{i}':{f'U{i}':F(1),f'V{i}':F(267,40)}})
    for x in 'ALC':out[f'{x}3']={w:r*cap[ei[f'{x}3',w]]-load[ei[f'{x}3',w]] for w in adj[f'{x}3']}
    out.update({mirror(f):{mirror(w):a for w,a in d.items()} for f,d in list(out.items())})
    return join(byp,[r*x for x in demand(F(1))],{f:[((f,w,'O'),a) for w,a in d.items()] for f,d in out.items()},F(38))
R_full=exchange()
# ---------------- tight routing inequalities ----------------
def combinations(parts, pairs, targets):
    """Express each target as a combination of a(P) - b_j for positive paths.
    Solve for small coefficients, then check the identities over the rationals.
    Coordinates are the edge lengths followed by the values of the sessions."""
    import numpy as np
    from scipy.optimize import linprog

    forms = []
    for k, path, amount in parts:
        assert amount > 0
        row = Counter(ei[x, y] for x, y in zip(path, path[1:]))
        row[len(E) + k] -= 1
        forms.append(row)

    n = len(forms)
    matrix = np.zeros((len(E) + len(pairs), n))
    for col, row in enumerate(forms):
        for index, value in row.items():
            matrix[index, col] = value
    signed = np.hstack([matrix, -matrix])
    result = []
    for target in targets:
        rhs = np.zeros(matrix.shape[0])
        for index, value in target.items():
            rhs[index] = value
        lp = linprog(np.ones(2*n), A_eq=signed, b_eq=rhs, method='highs-ds')
        assert lp.success, lp.message
        weights = [(i, F(float(z)).limit_denominator(5000))
                   for i, z in enumerate(lp.x[:n] - lp.x[n:]) if abs(z) > 1e-9]
        check = Counter()
        for i, weight in weights:
            for index, value in forms[i].items():
                check[index] += weight * value
        check.subtract(target)
        assert not any(check.values()), target
        den = lcm(*(z.denominator for _, z in weights))
        result.append((den, [(i, int(den*z)) for i, z in weights]))
    return result

def critical_targets():
    """The free coordinates are OZ, U1O, U2O. On all other coordinates
    subtract the predicted distance and fan cut contributions."""
    anchors = [ei['U1','O'], ei['U2','O']]
    oz = ei['O','Z']
    for n, (u, v) in enumerate(E):
        target = Counter({n: 1})
        target[oz] -= 1
        for fan, anchor in enumerate(anchors, 1):
            if u.endswith(str(fan)) != v.endswith(str(fan)):
                target[anchor] -= 1
                target[oz] += 1
        yield target

EVEN = combinations(R_low + R_top, sess, [{e: 1, 51: -1} for e in range(51)]) + [(1, [])]
CRITICAL = combinations(R_star, allsess, critical_targets())
# ---------------- drawing ----------------
pos={'Z':(0,2100),'O':(0,-2100)}
for i in FANS:
    x0=21*(18*i-8)
    P={'U':x0-126,'V':x0,'Y':x0+126}
    for k,x in P.items():pos[f'{k}{i}']=(x,0)
    for a,b in(('L','U'),('R','Y')):pos[f'{a}{i}']=(2*P[b]//3,700);assert 2*P[b]%3==0
    for a,(b,c_) in(('A','UV'),('B','VY')):
        assert (3*P[b]+3*P[c_])%7==0;pos[f'{a}{i}']=((3*P[b]+3*P[c_])//7,300)
    for a,(b,c_) in(('C','UV'),('D','VY')):
        assert (3*P[b]+3*P[c_])%7==0;pos[f'{a}{i}']=((3*P[b]+3*P[c_])//7,-300)
g=0
from math import gcd
for x,y_ in pos.values():g=gcd(g,gcd(x,y_))
pos={k:(x//g,y_//g) for k,(x,y_) in pos.items()}
def orient(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def okpair(e,f):
    a,b=E[e];c,d=E[f];pa,pb,pc,pd=(pos[x] for x in(a,b,c,d))
    com={a,b}&{c,d}
    if com:
        w=com.pop();o1=b if a==w else a;o2=d if c==w else c
        o=orient(pos[w],pos[o1],pos[o2]);dot=sum((pos[o1][k]-pos[w][k])*(pos[o2][k]-pos[w][k]) for k in(0,1))
        return o!=0 or dot<0
    s=orient(pa,pb,pc)*orient(pa,pb,pd)>0;t=orient(pc,pd,pa)*orient(pc,pd,pb)>0
    return s or t
bad=[(E[e],E[f]) for e in range(52) for f in range(e) if not okpair(e,f)]
assert not bad,bad[:10]
print('drawing ok; parts',[len(x) for x in(R_zero,R_low,R_top,R_star,R_full)],file=sys.stderr)
# ---------------- merged network with 27 vertices ----------------
V7=[v for v in V if v not in('R1','R2')]
rep={'R1':'L2','R2':'L3'}
mv=lambda v:rep.get(v,v)
E7=[];cap7=[];psi=[]
for k,(a,b) in enumerate(E):
    x=(mv(a),mv(b))
    if k==51 or x not in E7:
        E7.append(x);cap7.append(cap[k])
    else:cap7[E7.index(x)]+=cap[k]
    psi.append(E7.index(x))
assert len(V7)==27 and len(E7)==50 and sum(cap7)==227 and E7[-1]==('O','Z')
adj7=defaultdict(list)
for a,b in E7:adj7[a].append(b);adj7[b].append(a)
def bfs7(s):
    d={s:0};q=[s]
    for u in q:
        for v in adj7[u]:
            if v not in d:d[v]=d[u]+1;q.append(v)
    return d
dist7={v:bfs7(v) for v in V7}
assert all(dist7[mv(s)][mv(t)]==dist[s][t] for s,t in sess.values())
for R in(R_zero,R_low,R_top):
    for k,p,a in R:
        q=[mv(x) for x in p];assert len(set(q))==len(q)
pos7={v:(7*pos[v][0],7*pos[v][1]) for v in V7}
for i in(1,2):
    pos7[f'L{i+1}']=(3*pos[f'Y{i}'][0]+3*pos[f'U{i+1}'][0],pos['Z'][1])   # (Z + 3 Y + 3 U) / 7
def okpair7(e,f):
    a,b=E7[e];c,d=E7[f];pa,pb,pc,pd=(pos7[x] for x in(a,b,c,d))
    com={a,b}&{c,d}
    if com:
        w=com.pop();o1=b if a==w else a;o2=d if c==w else c
        o=orient(pos7[w],pos7[o1],pos7[o2]);dot=sum((pos7[o1][k]-pos7[w][k])*(pos7[o2][k]-pos7[w][k]) for k in(0,1))
        return o!=0 or dot<0
    return orient(pa,pb,pc)*orient(pa,pb,pd)>0 or orient(pc,pd,pa)*orient(pc,pd,pb)>0
bad=[(E7[e],E7[f]) for e in range(50) for f in range(e) if not okpair7(e,f)];assert not bad,bad[:5]
# ---------------- output ----------------
def wrap(items,per=1,ind='  '):
    lines=[];cur=ind
    for k,x in enumerate(items):
        s=x+(', ' if k<len(items)-1 else ']')
        if len(cur)+len(s)>98:lines.append(cur.rstrip());cur=ind+' '
        cur+=s
    lines.append(cur);return '\n'.join(lines)
out=[]
def deflist(name,ty,items,doc):
    out.append(f'/-- {doc} -/\ndef {name} : {ty} :=\n'+wrap(['['+items[0]]+items[1:] if len(items)>1 else ['['+items[0]])+'\n')
def rout(name,parts,doc):
    D=1
    for _,_,a in parts:D=lcm(D,a.denominator)
    items=[]
    for k,p,a in parts:
        steps=', '.join(f'({ei[x,y_]}, {vi[y_]})' for x,y_ in zip(p,p[1:]))
        items.append(f'({k}, [{steps}], {int(a*D)})')
    deflist(name,'List (ℕ × List (ℕ × ℕ) × ℕ)',items,doc+f' Amounts are multiples of `1 / {D}`.')
    return D
deflist('endsT','List (ℕ × ℕ)',[f'({vi[a]}, {vi[b]})' for a,b in E],'The ends of the 52 edges. The last edge is `OZ`.')
deflist('capT','List ℕ',[str(c) for c in cap],'The capacities, with 38 for `OZ`.')
deflist('sessT','List (ℕ × ℕ)',[f'({vi[a]}, {vi[b]})' for a,b in (sess[n] for n in names)],'Source and destination of the 60 sessions. The first twelve are the local sessions of fans 1, 2.')
deflist('exchT','List (ℕ × ℕ)',[f'({vi[a]}, {vi[b]})' for a,b in exch],'The local sessions of fans 1 and 2 with destinations in the other fan.')
deflist('distT','List (List ℕ)',['['+', '.join(str(dist[a][b]) for b in V)+']' for a in V],'Distances between all vertices.')
deflist('posT','List (ℤ × ℤ)',[f'({pos[a][0]}, {pos[a][1]})' for a in V],'A straight-line drawing.')
deflist('sendT','List (ℕ × ℕ × ℕ × ℕ)',[f'({t["e"]}, {vi[t["tx"]]}, {vi[t["rx"]]}, {t["st"]})' for t in T],'The transmissions: edge, sender, receiver and stage.')
row=lambda x:'['+', '.join(f'({mi[n]}, {z})' for n,z in sorted(x.items(),key=lambda y:mi[y[0]]))+']'
deflist('rowT','List (List (ℕ × ℤ))',[row(t['vec']) for t in T],'The transmitted symbols as integer combinations of the 60 messages.')
lab=lambda g:str(mi[g[1]]) if g[0]=='m' else str(60+g[1])
cert=lambda c:'['+', '.join(f'({lab(g)}, {z})' for g,z in c)+']'
deflist('certT','List (List (ℕ × ℤ))',[cert(t['cert']) for t in T],'How the sender computes each symbol. The entry `(n, z)` stands for `z` times message `n` if\n`n < 60`, and for `z` times the symbol of transmission `n - 60` otherwise.')
deflist('decT','List (List (ℕ × ℤ))',[cert(c) for c in dec],'How the destinations compute the messages, in the same notation.')
D=[rout('routeZero',R_zero,'Routing at rate `2/5` with capacity 0 on `OZ`.'),rout('routeLow',R_low,'Routing at rate `55/56` with capacity `489/14` on `OZ`.'),
   rout('routeTop',R_top,'Routing at rate 1 with capacity 39 on `OZ`.'),rout('routeStar',R_star,'Routing at rate `227/228` if the fraction `634/681` is exchanged.'),
   rout('routeFull',R_full,'Routing at rate `39/40` if all local traffic is exchanged.')]
deflist('evenT','List (ℕ × List (ℕ × ℤ))',[f'({d}, ['+', '.join(f'({n}, {z})' for n,z in l)+'])' for d,l in EVEN],'For each edge `e`, a number `d` and coefficients that combine the paths of `routeLow` and\n`routeTop` to `d` times the difference of the lengths of `e` and `OZ`.')
deflist('criticalT','List (ℕ × List (ℕ × ℤ))',
        [f'({d}, [' + ', '.join(f'({n}, {z})' for n, z in l) + '])' for d, l in CRITICAL],
        'Coefficients of paths in routeStar determining each of the 52 edge lengths\nfrom the lengths of OZ, U₁O and U₂O at the traffic breakpoint.')
vj={v:k for k,v in enumerate(V7)}
deflist('mergeV','List ℕ',[str(vj[mv(v)]) for v in V],'The 27-vertex network: images of the vertices. `R` of fans 1, 2 is identified with `L` of fans 2, 3.')
deflist('mergeE','List ℕ',[str(k) for k in psi],'Images of the edges. Parallel edges are merged.')
deflist('endsM','List (ℕ × ℕ)',[f'({vj[a]}, {vj[b]})' for a,b in E7],'The ends of the 50 edges.')
deflist('capM','List ℕ',[str(c) for c in cap7],'The capacities.')
deflist('distM','List (List ℕ)',['['+', '.join(str(dist7[a][b]) for b in V7)+']' for a in V7],'Distances.')
deflist('posM','List (ℤ × ℤ)',[f'({pos7[a][0]}, {pos7[a][1]})' for a in V7],'A straight-line drawing.')
print('denominators',D,file=sys.stderr)
head='''import Mathlib.Data.Nat.Notation
import Mathlib.Data.Int.Notation

/-!
# Tables of the network

Vertices: `O = 0`, `Z = 1`, and `U, V, Y, A, B, C, D, L, R` of fan `i` are `9 i - 7, ..., 9 i + 1`.

This file is written by `scripts/gen.py`. The tables are only data. All their properties are
checked in the files that use them.
-/

set_option maxHeartbeats 4000000

namespace PlanarGap.Data

'''
open(sys.argv[1],'w').write(head+'\n'.join(out)+'\nend PlanarGap.Data\n')
