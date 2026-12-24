"""Separate model of the Lean definitions. Exact arithmetic, standard library only.

Prints the DATA lines that Trace.lean prints from the Lean definitions, then checks the laws
themselves against a plain sum over all spin fields. On the small boards every state is listed. On the
tori every set of marks is listed with every pose, weighted by the number of phase fields behind it.
Written from the English (rooms, doors, letters; the turning ant from its geometry), not from the Lean.
"""
from fractions import Fraction as F
from itertools import product
from collections import Counter

def marks(word):
    out = [sum(c == 'L' for c in word[:k]) % 2 for k in range(len(word))]
    return [1 - x for x in out] if 2 * sum(out) > len(word) else out

def ising(nv, bonds, w, o):
    """Unnormalised <s_o s_v> with tanh K = w, by listing the spin fields. The weight of a bond is
    1 + w s s', which is exp(K s s') up to a constant factor."""
    S = [F(0)] * nv
    for s in product((1, -1), repeat=nv):
        p = F(1)
        for u, v in bonds: p *= 1 + w * s[u] * s[v]
        for v in range(nv): S[v] += p * s[o] * s[v]
    return [x / S[o] for x in S]

# ---- boards: ends[door] = (room, room); order[room] = its sides clockwise, side = 2*door + end
class Board:
    def __init__(b, ends, order):
        b.ends, b.order = ends, order
        b.nxt = {s: o[(i + 1) % len(o)] for o in order for i, s in enumerate(o)}
        assert sorted(b.nxt) == list(range(2 * len(ends)))
        assert all(b.room(s) == r for r, o in enumerate(order) for s in o)
    def room(b, s): return b.ends[s // 2][s % 2]
    def step(b, word, f, s):
        k = f[s // 2]; f = list(f); f[s // 2] = (k + 1) % len(word)
        return tuple(f), b.nxt[s ^ 1 if word[k] == 'L' else s]
    def charge(b, mk, f, s):
        odd = Counter([b.room(s)])
        for (u, v), k in zip(b.ends, f):
            if mk[k]: odd[u] += 1; odd[v] += 1
        return tuple(sorted(r for r, c in odd.items() if c % 2))

TRI = Board([(0, 1), (1, 2), (2, 0)], [[0, 5], [1, 2], [3, 4]])
MIX = Board([(0, 1), (0, 1), (1, 1), (1, 2)], [[0, 2], [1, 4, 3, 5, 6], [7]])
STAR = Board([(0, 1), (0, 2), (0, 3)], [[0, 4, 2], [1], [3], [5]])
APART = Board([(0, 1), (2, 3)], [[0], [1], [2], [3]])        # not connected

def count(b, word):
    mk, n, E, V = marks(word), len(word), len(b.ends), len(b.order)
    tot, rooms, sides, doors, vis, kept, images = 0, Counter(), Counter(), Counter(), Counter(), True, set()
    for f in product(range(n), repeat=E):
        for s in range(2 * E):
            tot += 1; q = b.charge(mk, f, s); t = b.step(word, f, s)
            kept &= b.charge(mk, *t) == q; images.add(t)
            if q == (0,):
                rooms[b.room(s)] += 1; sides[s] += 1; doors[s // 2] += 1
                vis[tuple(mk[k] for k in f), s] += 1
    m, N = sum(mk), sum(rooms.values()); w = F(m, n - m)
    G = ising(V, b.ends, w, 0); deg = [len(o) for o in b.order]
    chi = sum(d * g for d, g in zip(deg, G))
    assert len(images) == tot and kept
    assert all(F(rooms[v], N) == deg[v] * G[v] / chi for v in range(V))
    assert all(F(sides[s], N) == G[b.room(s)] / chi for s in range(2 * E))
    assert all(F(doors[e], N) == (G[b.ends[e][0]] + G[b.ends[e][1]]) / chi for e in range(E))
    assert all(c == m ** sum(A) * (n - m) ** (E - sum(A)) for (A, _), c in vis.items())
    return tot, N, [rooms[v] for v in range(V)], deg

def run(b, word, T):
    mk, f, s, out = marks(word), (0,) * len(b.ends), 0, []
    for _ in range(T):
        out.append(f"{s}:{f[s // 2]}:{list(b.charge(mk, f, s))}"); f, s = b.step(word, f, s)
    return out

# ---- the turning ant, from geometry: x east, y south, heading as a vector
HEAD = {'N': (0, -1), 'E': (1, 0), 'S': (0, 1), 'W': (-1, 0)}
NAME = {v: k for k, v in HEAD.items()}
rot = lambda d, c: (-d[1], d[0]) if c == 'R' else (d[1], -d[0])      # y points down

class Torus:
    def __init__(t, M, N): t.M, t.N = M, N; t.sites = list(product(range(M), range(N)))
    def right_square(t, p, d):
        """Behind the ant and to its right: the square on the right of the step just made. Its centre is
        half a step back and half a step right of the site; name it by its northwest corner."""
        r = rot(d, 'R'); cx, cy = 2 * p[0] - d[0] + r[0], 2 * p[1] - d[1] + r[1]
        return ((cx - 1) // 2 % t.M, (cy - 1) // 2 % t.N)
    def corners(t, q): return [((q[0] + i) % t.M, (q[1] + j) % t.N) for i in (0, 1) for j in (0, 1)]
    def step(t, word, f, p, d):
        k = f[p]; d = rot(d, word[k]); f = {**f, p: (k + 1) % len(word)}
        return f, ((p[0] + d[0]) % t.M, (p[1] + d[1]) % t.N), d
    def run(t, word, T):
        mk, f, p, d, out = marks(word), {s: 0 for s in t.sites}, (0, 0), HEAD['N'], []
        for _ in range(T):
            q = t.right_square(p, d)
            out.append(f"{p[0]},{p[1]},{NAME[d]},{q[0]},{q[1]},{f[p]},{sum(mk[f[c]] for c in t.corners(q))}")
            f, p, d = t.step(word, f, p, d)
        return out
    def count(t, word, O):
        """List every set of marks with every pose, weighted by the number of phase fields behind it."""
        mk, n = marks(word), len(word); m = sum(mk)
        sq = [q for q in t.sites if sum(q) % 2 == 0]
        poses = [(p, d, t.right_square(p, d)) for p in t.sites for d in HEAD.values()
                 if (sum(p) % 2 == 0) == (d[0] == 0)]
        by = {}
        for x in poses: by.setdefault(x[2], []).append(x)
        assert sorted(by) == sorted(sq) and all(len(v) == 4 for v in by.values())
        cor = [t.corners(q) for q in sq]
        bit = {s: i for i, s in enumerate(t.sites)}
        cm = [sum(1 << bit[c] for c in cs) for cs in cor]
        face, site = Counter(), Counter()
        for A in range(1 << len(t.sites)):
            odd = {q for q, c in zip(sq, cm) if bin(A & c).count('1') % 2} ^ {O}
            if len(odd) == 1:
                k = bin(A).count('1'); wt = m ** k * (n - m) ** (len(t.sites) - k)
                for p, d, q in by[odd.pop()]: face[q] += wt; site[p] += wt
        ix = {q: i for i, q in enumerate(sq)}
        meet = {p: [ix[q] for q in t.sites if sum(q) % 2 == 0 for c in t.corners(q) if c == p] for p in t.sites}
        assert all(len(v) == 2 for v in meet.values())
        G = ising(len(sq), list(meet.values()), F(m, n - m), ix[O]); chi = sum(G); N = sum(face.values())
        assert all(F(face[q], N) == G[ix[q]] / chi for q in sq)
        assert all(F(site[p], N) == (G[meet[p][0]] + G[meet[p][1]]) / (4 * chi) for p in t.sites)
        return N, [face[s] for s in t.sites]

def main():
    for name, b in (('triangle', TRI), ('mixed', MIX)):
        for w in ('RRRLL', 'LLR'):
            tot, N, rooms, deg = count(b, w); print('DATA', name, w, tot, N, rooms, 'true', deg)
    print('DATA run triangle RRRLL', *run(TRI, 'RRRLL', 300))
    print('DATA run mixed LLR', *run(MIX, 'LLR', 300))
    print('DATA run torus 4 4 RRRLL', *Torus(4, 4).run('RRRLL', 400))
    print('DATA run torus 4 6 LLR', *Torus(4, 6).run('LLR', 400))
    print('DATA torus 2 2 RRRLL', *Torus(2, 2).count('RRRLL', (0, 0)))
    print('DATA torus 2 4 LLR', *Torus(2, 4).count('LLR', (1, 1)))
    for name, b in (('star', STAR), ('two separate doors', APART), ('triangle', TRI), ('mixed', MIX)):
        for w in ('RLRRL', 'LRL'): count(b, w)
    N, face = Torus(4, 4).count('RRRLL', (0, 0))
    assert N == 71399282500 and face[0] == 20064538628
    print('room, side, door and mark laws exact on 12 pairs of board and word (4 boards, 4 words), every state listed')
    print('square and site laws exact on the 2x2, 2x4 and 4x4 tori; 4x4 RRRLL sector', N, 'home', face[0])
main()
