"""Separate model of the sampling definitions. Exact arithmetic, standard library only.

Prints the run that Trace.lean prints from the Lean definitions, then checks on small tori:
- 4x4 RRRLL: the size of the sector, and the cycle of the blank start, which fails both sides
- every cycle of the sector on two smaller tori, where the two sides must agree
"""
from fractions import Fraction as F
from itertools import product
from collections import Counter

STEP = {'N': (0, -1), 'E': (1, 0), 'S': (0, 1), 'W': (-1, 0)}
CW = 'NESW'
SQUARE = {'N': (0, 0), 'E': (-1, 0), 'S': (-1, -1), 'W': (0, -1)}
turn = lambda d, k: CW[(CW.index(d) + k) % 4]

class Board:
    def __init__(s, M, N, a):
        s.M, s.N, s.a, s.n = M, N, a, a + 2
        s.word = 'R' * a + 'LL'
        s.sites = list(product(range(M), range(N)))
        s.ix = {p: i for i, p in enumerate(s.sites)}
        s.even = [q for q in s.sites if sum(q) % 2 == 0]
    def at(s, p, v): return ((p[0] + v[0]) % s.M, (p[1] + v[1]) % s.N)
    def face(s, p, d): return s.at(p, SQUARE[d])
    def move(s, st):
        ph, p, d = st
        i = s.ix[p]; k = ph[i]
        d = turn(d, 1 if s.word[k] == 'R' else -1)
        return ph[:i] + ((k + 1) % s.n,) + ph[i+1:], s.at(p, STEP[d]), d
    # A mark records an odd number of L's already used in the cycle.
    def marks(s, ph): return tuple(s.word[:k].count('L') % 2 for k in ph)
    def degree(s, A, q): return sum(A[s.ix[s.at(q, v)]] for v in ((0,0),(1,0),(1,1),(0,1)))
    def sector(s, X):
        A, p, d = X
        if (sum(p) % 2 == 0) != (d in 'NS'): return False
        h = s.face(p, d)
        return all(s.degree(A, q) % 2 == ((q == (0,0)) != (q == h)) for q in s.even)
    def visibles(s):
        poses = [(p, d) for p in s.sites for d in CW if (sum(p) % 2 == 0) == (d in 'NS')]
        for A in product((0, 1), repeat=len(s.sites)):
            odd = {q for q in s.even if s.degree(A, q) % 2}
            for p, d in poses:
                if odd == {(0,0)} ^ {s.face(p, d)}: yield A, p, d
    def see(s, st): return s.marks(st[0]), st[1], st[2]
    def cycle(s, st):
        out, x = [], st
        while True:
            out.append(x); x = s.move(x)
            if x == st: return out
    def sides(s, cyc, pi):
        seen, adds = Counter(), Counter()
        for st in cyc:
            X = s.see(st); seen[X] += 1
            i = s.ix[st[1]]
            if not X[0][i] and s.word[st[0][i]] == 'L': adds[X] += 1
        T = len(cyc)
        law = all(F(seen[X], T) == v for X, v in pi.items())
        bad = sum(abs(F(adds[X], T) - F(c, T) / (s.a + 1)) for X, c in seen.items()
                  if not X[0][s.ix[X[1]]])
        return law, bad, seen

def reference(b):
    w = {X: (b.a + 1) ** (len(b.sites) - sum(X[0])) for X in b.visibles()}
    Z = sum(w.values())
    return {X: F(v, Z) for X, v in w.items()}, Z

b = Board(4, 4, 3)
st = ((0,) * 16, (0, 0), 'N')
rows = []
for t in range(401):
    ph, p, d = st; f = b.face(p, d)
    rows.append(','.join(map(str, (t, *p, d, *f, ph[b.ix[p]], b.degree(b.marks(ph), f)))))
    st = b.move(st)
print('DATA run sampling 4 4 RRRLL', *rows)

pi, Z = reference(b)
home = sum(v for X, v in pi.items() if b.face(X[1], X[2]) == (0, 0))
assert len(pi) == 16384 and Z == 71399282500 and f'{float(home):.6f}' == '0.281019'
print("4x4 RRRLL sector: 16384 visible states, 71399282500 full states, home 0.281019")
cyc = b.cycle(((0,) * 16, (0, 0), 'N'))
law, bad, seen = b.sides(cyc, pi)
h = F(sum(c for X, c in seen.items() if b.face(X[1], X[2]) == (0, 0)), len(cyc))
assert len(cyc) == 12860 and len(seen) == 1068 and f'{float(h):.6f}' == '0.318663'
assert f'{float(bad):.5f}' == '0.07076' and not law
print("blank 4x4 cycle: 12860 moves, 1068 visible states, home 0.318663, add-rate error 0.07076")

for M, N, a in ((2, 4, 1), (2, 2, 3)):
    b = Board(M, N, a); pi, Z = reference(b)
    todo = {(ph, X[1], X[2]) for X in pi
            for ph in product(*[(a + 1,) if m else range(a + 1) for m in X[0]])}
    assert len(todo) == Z
    total, adds, n, good = Counter(), Counter(), 0, 0
    for x in todo:
        X = b.see(x); assert b.sector(X); total[X] += 1
        if x[0][b.ix[x[1]]] == a: adds[X] += 1
    assert all(F(c, Z) == pi[X] for X, c in total.items())
    assert all((a + 1) * adds[X] == c for X, c in total.items() if not X[0][b.ix[X[1]]])
    while todo:
        cyc = b.cycle(next(iter(todo))); assert todo.issuperset(cyc); todo.difference_update(cyc)
        law, bad, _ = b.sides(cyc, pi); assert law == (bad == 0)
        n += 1; good += law
    print(f"{M}x{N} a={a}: {Z} full states in {n} cycles, both sides agree on every cycle, both true on {good}")
