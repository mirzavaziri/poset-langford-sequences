#!/usr/bin/env python3
"""Langford-type arrangements of poset elements: independent checks.

A Langford sequence of a finite poset P is a word in which every element x occurs exactly twice, such that
  (L1) the two copies of x enclose exactly d(x) = |{y : y <= x}| entries, and
  (L2) every enclosed entry is comparable with x.
For the chain 1 < 2 < ... < n this is Langford's classical problem. Equivalently, the closed windows of two
incomparable elements are disjoint.

This script recomputes, by exhaustive search, the values that the LangPos game (https://langpos.arith.land)
relies on, and prints PASS or FAIL for each claim. Python 3.8+, standard library only.
Exit status 0 exactly when every check passes.

    python3 poset_langford.py          # all checks (about two and a half minutes)
    python3 poset_langford.py --quick  # posets up to 6 elements, trees up to 8 vertices (under 30 seconds)
"""
import itertools
import math
import sys
import time

T0 = time.time()
RESULTS = []


def check(name, ok, detail=''):
    RESULTS.append(bool(ok))
    print(('PASS' if ok else 'FAIL') + '  ' + name + (('   [' + detail + ']') if detail else ''), flush=True)


def section(title):
    print('\n== ' + title + '  (%.1f s)' % (time.time() - T0), flush=True)


# ------------------------------------------------------------------ posets

class Poset:
    """A finite poset on 0..n-1 given by leq[x] = bitmask of the y with x <= y (closed under transitivity)."""

    def __init__(self, labels, above):
        self.n = len(labels)
        self.labels = list(labels)
        self.up = list(above)                       # up[x]: bitmask of y >= x
        self.down = [0] * self.n
        for x in range(self.n):
            for y in range(self.n):
                if self.up[x] >> y & 1:
                    self.down[y] |= 1 << x
        self.d = [bin(m).count('1') for m in self.down]
        self.comp = [self.up[x] | self.down[x] for x in range(self.n)]

    def leq(self, x, y):
        return bool(self.up[x] >> y & 1)

    def c(self):
        return sum(bin(self.comp[x]).count('1') - 1 for x in range(self.n)) // 2


def make(labels, rel):
    """Poset from labels and a list of pairs (a, b) meaning a < b, closed transitively."""
    n = len(labels)
    up = [1 << x for x in range(n)]
    for a, b in rel:
        up[a] |= 1 << b
    changed = True
    while changed:
        changed = False
        for x in range(n):
            m = up[x]
            for y in range(n):
                if m >> y & 1 and up[y] & ~m:
                    m |= up[y]
            if m != up[x]:
                up[x] = m
                changed = True
    return Poset(labels, up)


def chain(n):
    return make([str(i + 1) for i in range(n)], [(i, i + 1) for i in range(n - 1)])


def div_lattice(N):
    ds = [e for e in range(1, N + 1) if N % e == 0]
    up = [sum(1 << j for j, b in enumerate(ds) if b % a == 0) for a in ds]
    P = Poset([str(e) for e in ds], up)
    P.values = ds
    return P


def spider(legs):
    labels, rel = [], []
    for l, ln in enumerate(legs):
        for i in range(ln):
            labels.append(chr(97 + l) + str(i + 1))
            if i:
                rel.append((len(labels) - 2, len(labels) - 1))
    labels.append('top')
    top = len(labels) - 1
    k = 0
    for ln in legs:
        k += ln
        rel.append((k - 1, top))
    return make(labels, rel)


def ordinal_sum(P, Q):
    """P (+) Q: every element of Q above every element of P."""
    n = P.n + Q.n
    upP = [P.up[x] | (((1 << Q.n) - 1) << P.n) for x in range(P.n)]
    upQ = [Q.up[y] << P.n for y in range(Q.n)]
    return Poset(P.labels + ['q' + l for l in Q.labels], upP + upQ)


def components(P):
    seen = [-1] * P.n
    c = 0
    for s in range(P.n):
        if seen[s] >= 0:
            continue
        st = [s]
        seen[s] = c
        while st:
            x = st.pop()
            for y in range(P.n):
                if P.comp[x] >> y & 1 and seen[y] < 0:
                    seen[y] = c
                    st.append(y)
        c += 1
    return c


# ------------------------------------------------------------------ checking and finding sequences

def judge(P, word, dist=None):
    """Is the word (list of element indices, None for a hole) a Langford sequence of P?"""
    dist = P.d if dist is None else dist
    at = [[] for _ in range(P.n)]
    for k, x in enumerate(word):
        if x is not None:
            at[x].append(k)
    if any(len(a) != 2 for a in at):
        return False
    for x in range(P.n):
        i, j = at[x]
        if j - i - 1 != dist[x]:
            return False
        for k in range(i + 1, j):
            if word[k] is not None and not (P.comp[x] >> word[k] & 1):
                return False
    return True


def solve(P, limit=0, keep=0, dist=None, hole=None, collect=None):
    """Count Langford sequences of P (window lengths dist, default d), filling the leftmost empty position first.

    hole: an index left blank (it counts as a position). Returns (count, found sequences)."""
    n = P.n
    dist = P.d if dist is None else dist
    L = 2 * n + (1 if hole is not None else 0)
    pos = [-1] * L
    inside = [0] * L               # inside[k]: bitmask of placed elements whose open window contains k
    if hole is not None:
        pos[hole] = -2
    comp = P.comp
    order = sorted(range(n), key=lambda x: -dist[x])
    used = [False] * n
    state = {'count': 0, 'free': sum(1 << k for k in range(L) if pos[k] == -1)}
    found = []

    def rec(p):
        while p < L and pos[p] != -1:
            p += 1
        if p == L:
            state['count'] += 1
            if len(found) < keep:
                found.append([None if v == -2 else v for v in pos])
            return limit and state['count'] >= limit
        for x in order:
            if used[x]:
                continue
            q = p + dist[x] + 1
            if q >= L or pos[q] != -1:
                continue
            cx = comp[x]
            if (inside[p] | inside[q]) & ~cx:
                continue
            ok = True
            for k in range(p + 1, q):
                v = pos[k]
                if v >= 0 and not (cx >> v & 1):
                    ok = False
                    break
            if not ok:
                continue
            used[x] = True
            pos[p] = pos[q] = x
            free = state['free'] & ~((1 << p) | (1 << q))
            # forward check: every unused element still has two free positions at its distance
            dead = False
            for z in order:
                if not used[z] and not (free & (free >> (dist[z] + 1))):
                    dead = True
                    break
            if dead:
                pos[p] = pos[q] = -1
                used[x] = False
                continue
            state['free'] = free
            bit = 1 << x
            for k in range(p + 1, q):
                inside[k] |= bit
            stop = rec(p + 1)
            for k in range(p + 1, q):
                inside[k] &= ~bit
            pos[p] = pos[q] = -1
            used[x] = False
            state['free'] |= (1 << p) | (1 << q)
            if stop:
                return True
        return False

    rec(0)
    return state['count'], found


def has_sequence(P, **kw):
    return solve(P, limit=1, **kw)[0] > 0


def parse(P, s):
    return [P.labels.index(t) for t in s.split()]


# ------------------------------------------------------------------ necessary conditions

def parity(P):
    return (P.n + P.c()) % 2 == 0


def antichains(P):
    out = []

    def rec(i, cur, mask):
        if i == P.n:
            if cur:
                out.append(list(cur))
            return
        rec(i + 1, cur, mask)
        if not (P.comp[i] & mask):
            cur.append(i)
            rec(i + 1, cur, mask | 1 << i)
            cur.pop()
    rec(0, [], 0)
    return out


def antichain_witness(P):
    for A in antichains(P):
        if sum(P.d[x] + 2 for x in A) > 2 * P.n:
            return A
    return None


def top_witness(P):
    """A maximal element that is not the top of a 3-element chain, or -1."""
    for y in range(P.n):
        if P.up[y] != 1 << y:
            continue
        below = P.down[y] & ~(1 << y)
        if not any(P.down[b] & below & ~(1 << b) for b in range(P.n) if below >> b & 1):
            return y
    return -1


def fits(P, K, z):
    """z fits under the chain K: d(z) <= sum over w in N(K + z) of 1 + eps(w)."""
    Kz = K + [z]
    cap = 0
    for w in range(P.n):
        if w in Kz or not all(P.comp[k] >> w & 1 for k in Kz):
            continue
        eps = 1 if (w != z and P.leq(w, z) and P.d[w] + 2 <= P.d[z] and fits(P, Kz, w)) else 0
        cap += 1 + eps
    return P.d[z] <= cap


def nested(P, z, x):
    return z != x and P.leq(z, x) and P.d[z] + 2 <= P.d[x] and fits(P, [x], z)


def hall_witness(P):
    """An antichain A with sum d(x) > sum kappa_A(z), as (A, lhs, rhs), or None."""
    for A in antichains(P):
        lhs = sum(P.d[x] for x in A)
        rhs = 0
        for z in range(P.n):
            if z in A:
                continue
            withA = [x for x in A if P.comp[x] >> z & 1]
            rhs += 0 if not withA else 2 if len(withA) >= 2 or nested(P, z, withA[0]) else 1
        if lhs > rhs:
            return A, lhs, rhs
    return None


def obstruction(P):
    if not parity(P):
        return 'parity'
    if antichain_witness(P):
        return 'antichain'
    if top_witness(P) >= 0:
        return 'top'
    if hall_witness(P):
        return 'hall'
    return None


# ------------------------------------------------------------------ all posets up to isomorphism

def canon(n, up):
    """Canonical string of a poset: classes by (d, |up|), best adjacency string over permutations within classes."""
    down = [sum(1 for y in range(n) if up[y] >> x & 1) for x in range(n)]
    upc = [bin(up[x]).count('1') for x in range(n)]
    key = lambda x: (down[x], upc[x])
    idx = sorted(range(n), key=key)
    groups = []
    for x in idx:
        if groups and key(groups[-1][0]) == key(x):
            groups[-1].append(x)
        else:
            groups.append([x])
    best = None
    for choice in itertools.product(*[itertools.permutations(g) for g in groups]):
        order = [x for g in choice for x in g]
        s = ''.join('1' if up[a] >> b & 1 else '0' for a in order for b in order)
        if best is None or s < best:
            best = s
    return best


def all_posets(max_n):
    """All posets with at most max_n elements up to isomorphism: add a maximal element above a down-set."""
    level = {'1': [1]}
    by = {1: [[1]]}
    for n in range(1, max_n):
        nxt = {}
        for up in level.values():
            down = [sum(1 << y for y in range(n) if up[y] >> x & 1) for x in range(n)]
            for mask in range(1 << n):
                if any(mask >> x & 1 and down[x] & ~mask for x in range(n)):
                    continue
                new = [up[x] | ((1 << n) if mask >> x & 1 else 0) for x in range(n)] + [1 << n]
                c = canon(n + 1, new)
                if c not in nxt:
                    nxt[c] = new
        level = nxt
        by[n + 1] = list(nxt.values())
    return by


def table1(max_n):
    by = all_posets(max_n)
    rows = []
    for n in range(3, max_n + 1):
        conn = par = c345 = c39 = lang = 0
        for up in by[n]:
            P = Poset([str(i) for i in range(n)], up)
            if components(P) != 1:
                continue
            conn += 1
            if not parity(P):
                continue
            par += 1
            if not antichain_witness(P) and top_witness(P) < 0:
                c345 += 1
            if not hall_witness(P):
                c39 += 1
            if has_sequence(P):
                lang += 1
        rows.append((n, conn, par, c345, c39, lang))
    return rows, {k: len(v) for k, v in by.items()}


# ------------------------------------------------------------------ rooted trees

_TREES = {}


def trees(n):
    """Rooted unlabelled trees with n vertices, as canonical bracket strings."""
    if n in _TREES:
        return _TREES[n]
    if n == 1:
        _TREES[1] = ['()']
        return _TREES[1]
    allt = sorted((t, k) for k in range(1, n) for t in trees(k))
    out = set()

    def rec(rem, start, acc):
        if rem == 0:
            out.add('(' + ''.join(acc) + ')')
            return
        for i in range(start, len(allt)):
            t, k = allt[i]
            if k <= rem:
                acc.append(t)
                rec(rem - k, i, acc)
                acc.pop()
    rec(n - 1, 0, [])
    _TREES[n] = sorted(out)
    return _TREES[n]


def tree_poset(s, down):
    parent, st, vid = [], [], -1
    for ch in s:
        if ch == '(':
            vid += 1
            parent.append(st[-1] if st else -1)
            st.append(vid)
        else:
            st.pop()
    n = len(parent)
    rel = [((v, parent[v]) if down else (parent[v], v)) for v in range(1, n)]
    return make([str(i) for i in range(n)], rel), sum(1 for v in range(n) if v not in parent)


def table2(max_n):
    rows, up_shapes, up_hall_extra = [], True, []
    for n in range(3, max_n + 1):
        par = dn = upc = 0
        extra = 0
        for s in trees(n):
            D, leaves = tree_poset(s, True)
            if not parity(D):
                continue
            par += 1
            if has_sequence(D):
                dn += 1
            U, _ = tree_poset(s, False)
            if has_sequence(U):
                upc += 1
                if leaves > 2:
                    up_shapes = False
            elif not hall_witness(U):
                extra += 1
        rows.append((n, par, dn, upc))
        up_hall_extra.append(extra)
    return rows, up_shapes, up_hall_extra


# ------------------------------------------------------------------ divisor lattices, isomorphism

def factor(N):
    f, p = [], 2
    while p * p <= N:
        if N % p == 0:
            e = 0
            while N % p == 0:
                N //= p
                e += 1
            f.append((p, e))
        p += 1
    if N > 1:
        f.append((N, 1))
    return f


def isomorphic(P, Q):
    """Brute-force isomorphism test respecting d (enough for the small posets here)."""
    if P.n != Q.n or sorted(P.d) != sorted(Q.d):
        return False
    n = P.n
    cand = [[y for y in range(n) if Q.d[y] == P.d[x] and bin(Q.up[y]).count('1') == bin(P.up[x]).count('1')]
            for x in range(n)]
    img = [-1] * n
    used = [False] * n

    def rec(x):
        if x == n:
            return True
        for y in cand[x]:
            if used[y]:
                continue
            if all((P.up[x] >> z & 1) == (Q.up[y] >> img[z] & 1) and (P.up[z] >> x & 1) == (Q.up[img[z]] >> y & 1)
                   for z in range(x)):
                img[x] = y
                used[y] = True
                if rec(x + 1):
                    return True
                used[y] = False
        img[x] = -1
        return False
    return rec(0)


def is_lattice(P):
    for a in range(P.n):
        for b in range(P.n):
            ub = P.up[a] & P.up[b]
            joins = [z for z in range(P.n) if ub >> z & 1 and (P.up[z] & ub) == ub]
            lb = P.down[a] & P.down[b]
            meets = [z for z in range(P.n) if lb >> z & 1 and (P.down[z] & lb) == lb]
            if len(joins) != 1 or len(meets) != 1:
                return False
    return True


def witnessed_pairs(P, seqs):
    """req[x]: bitmask of the y below x (oriented by d) that occur in the window of x, or x in theirs."""
    req = [0] * P.n
    for s in seqs:
        at = {}
        for k, x in enumerate(s):
            at.setdefault(x, []).append(k)
        for x in range(P.n):
            i, j = at[x]
            for k in range(i + 1, j):
                y = s[k]
                if P.d[y] < P.d[x]:
                    req[x] |= 1 << y
                else:
                    req[y] |= 1 << x
    return req


def consistent_posets(P, seqs, cap=10 ** 9):
    """All posets Q on the ground set of P with d_Q = d_P in which every witnessed pair is comparable, i.e. all
    Q with seqs a subset of Lang(Q). Returned as lists of down-set bitmasks, at most cap of them."""
    n = P.n
    req = witnessed_pairs(P, seqs)
    order = sorted(range(n), key=lambda x: P.d[x])
    down = [0] * n
    out = []

    def closure(mask):
        c = mask
        m = mask
        while m:
            b = m & -m
            m ^= b
            c |= down[b.bit_length() - 1]
        return c

    def rec(i):
        if len(out) >= cap:
            return
        if i == n:
            out.append(list(down))
            return
        x = order[i]
        dx = P.d[x]
        cands = [y for y in order[:i] if P.d[y] < dx]
        base = closure(req[x]) | 1 << x
        if bin(base).count('1') > dx:
            return
        seen = set()

        def grow(mask, start):
            if len(out) >= cap:
                return
            size = bin(mask).count('1')
            if size == dx:
                if mask not in seen:
                    seen.add(mask)
                    down[x] = mask
                    rec(i + 1)
                    down[x] = 0
                return
            for k in range(start, len(cands)):
                y = cands[k]
                if mask >> y & 1:
                    continue
                nm = mask | closure(1 << y)
                if bin(nm).count('1') <= dx:
                    grow(nm, k + 1)
        grow(base, 0)
    rec(0)
    return out


def poset_from_down(labels, down):
    n = len(labels)
    up = [sum(1 << y for y in range(n) if down[y] >> x & 1) for x in range(n)]
    return Poset(labels, up)


def reconstruction_class(P):
    """Row of the reconstruction table for a Langford poset P: 'r1', 'r2', 'determined', 'iso', 'noniso'."""
    _, L = solve(P, keep=10 ** 6)
    own = P.down
    for s in L:
        if len(consistent_posets(P, [s], cap=2)) == 1:
            return 'r1'
    for s, t in itertools.combinations(L, 2):
        if len(consistent_posets(P, [s, t], cap=2)) == 1:
            return 'r2'
    Qs = [q for q in consistent_posets(P, L) if q != own]
    if not Qs:
        return 'finite r >= 3'
    key = sorted(map(tuple, L))
    twins = []
    for q in Qs:
        Q = poset_from_down(P.labels, q)
        cnt, LQ = solve(Q, keep=len(L) + 1)
        if cnt == len(L) and sorted(map(tuple, LQ)) == key:
            twins.append(Q)
    if not twins:
        return 'determined'
    return 'noniso' if any(not isomorphic(P, Q) for Q in twins) else 'iso'


_DIV_HAS = {}


def div_has(N):
    if N not in _DIV_HAS:
        _DIV_HAS[N] = has_sequence(div_lattice(N))
    return _DIV_HAS[N]


def lemma_block_positions(m):
    """Positions in 1..2m+6 of t_1..t_m, b_1, b_2, b_3 for m = 0 (mod 4), m >= 8, or m = 3 (mod 4), m >= 7."""
    e = lambda k: [0, 2, -4, -2][k % 4]
    P = {}
    if m % 4 == 0:
        c = m + 4
        for k in range(1, m + 1):
            P[('t', k)] = (c + e(k) - k, c + e(k) + k + 1)
        P[('b', 3)], P[('b', 1)], P[('b', 2)] = (1, 5), (m + 2, m + 4), (2 * m + 3, 2 * m + 6)
    else:
        c = m + 2
        for k in range(1, m - 3 + 1):
            P[('t', k)] = (c + e(k) - k, c + e(k) + k + 1)
        P[('t', m - 2)], P[('t', m)], P[('t', m - 1)] = (1, 2 * m - 2), (2, 2 * m + 3), (6, 2 * m + 5)
        P[('b', 1)], P[('b', 2)], P[('b', 3)] = (m, m + 2), (2 * m + 1, 2 * m + 4), (2 * m + 2, 2 * m + 6)
    return P


def defect_langford(defect, length):
    """A Langford sequence of defect `defect` and length `length`: the values defect, ..., defect + length - 1,
    the two copies of v exactly v positions apart. Largest value first. Returns a word of chain indices
    (index i stands for the value defect + i), or None."""
    L = 2 * length
    word = [None] * L

    def rec(i, free):
        if i < 0:
            return True
        v = defect + i
        for a in range(0, L - v):
            if free >> a & 1 and free >> (a + v) & 1:
                word[a] = word[a + v] = i
                if rec(i - 1, free & ~(1 << a) & ~(1 << (a + v))):
                    return True
                word[a] = word[a + v] = None
        return False
    return word if rec(length - 1, (1 << L) - 1) else None


# ------------------------------------------------------------------ the checks

def run(quick):
    section('Chains: Langford and Skolem')
    counts = [solve(chain(n))[0] for n in range(3, 9 if not quick else 8)]
    want = [2, 2, 0, 0, 52, 300][:len(counts)]
    check('chains n = 3..%d have %s Langford sequences' % (2 + len(counts), want), counts == want, str(counts))
    bad = [n for n in range(1, 13 if not quick else 10) if has_sequence(chain(n)) != (n % 4 in (0, 3))]
    check('a chain is Langford iff n = 0, 3 (mod 4)', not bad, str(bad))
    sk = [solve(chain(n), dist=[k for k in range(n)])[0] for n in range(1, 9)]
    check('Skolem variant (windows one shorter): 1, 0, 0, 6, 10, 0, 0, 504 sequences for n = 1..8',
          sk == [1, 0, 0, 6, 10, 0, 0, 504], str(sk))
    bad = []
    for k in range(1, 9):
        for h in range(0, 2 * k + 1):
            want_ = ((h + 1) % 2 == 1 and k % 4 in (0, 3)) or ((h + 1) % 2 == 0 and k % 4 in (1, 2))
            if has_sequence(chain(k), hole=h) != want_:
                bad.append((k, h + 1))
    check('chain C_k with a hole at h: exists iff h odd and k = 0, 3 or h even and k = 1, 2 (mod 4), k <= 8',
          not bad, str(bad))

    section('Definition, examples and necessary conditions')
    D54 = div_lattice(54)
    check('D(54): 3 6 18 3 2 54 6 2 9 18 27 1 9 1 54 27 is a Langford sequence',
          judge(D54, parse(D54, '3 6 18 3 2 54 6 2 9 18 27 1 9 1 54 27')))
    # (L2) <=> closed windows of incomparable elements are disjoint, on random words with (L1)
    import random
    rng = random.Random(3)
    bad = 0
    for trial in range(400):
        P = random_poset(rng.randint(3, 7), rng)
        cnt, found = solve(P, keep=50)
        for s in found:
            at = {}
            for k, x in enumerate(s):
                at.setdefault(x, []).append(k)
            for x in range(P.n):
                for y in range(x + 1, P.n):
                    if not P.comp[x] >> y & 1:
                        (a, b), (c, d) = at[x], at[y]
                        if not (b < c or d < a):
                            bad += 1
            if s[::-1] not in found and len(found) < 50:
                bad += 1
    check('in every sequence found, closed windows of incomparable elements are disjoint, and reverses are '
          'sequences too (400 random posets)', bad == 0, str(bad))
    # naive version: the multisets {d(x)} are the Catalan family
    by = all_posets(6)
    bad = []
    for n in range(1, 7):
        ms = set()
        for up in by[n]:
            P = Poset([str(i) for i in range(n)], up)
            ms.add(tuple(sorted(P.d)))
        seqs = [a for a in itertools.product(range(1, n + 1), repeat=n)
                if all(a[i] <= a[i + 1] for i in range(n - 1)) and all(a[i] <= i + 1 for i in range(n))]
        if ms != set(seqs) or len(ms) != math.comb(2 * n, n) // (n + 1):
            bad.append(n)
    check('the multisets {d(x)} are exactly the sequences 1 <= a_1 <= ... <= a_n with a_i <= i (Catalan), n <= 6',
          not bad, str(bad))
    check('the number of posets up to isomorphism is 1, 2, 5, 16, 63, 318 for n = 1..6',
          [len(by[n]) for n in range(1, 7)] == [1, 2, 5, 16, 63, 318])
    H = make(list('abcde'), [(2, 3), (3, 4), (0, 4), (1, 4)])
    hw = hall_witness(H)
    check('c < d < e and a, b < e: parity, antichain and top conditions hold, the Hall-type inequality fails '
          'for {a, b, d} (4 > 3), no sequence', parity(H) and not antichain_witness(H) and top_witness(H) < 0
          and hw is not None and hw[1:] == (4, 3) and not has_sequence(H))
    B2T = make(['0', 'a', 'b', '1', 'T'], [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)])
    R2 = make(list('abcde'), [(0, 1), (1, 2), (1, 3), (2, 4), (3, 4)])
    check('B_2 with a new top, and a < b < c, d < e: every necessary condition holds, no sequence',
          all(obstruction(P) is None and not has_sequence(P) for P in (B2T, R2)))
    # weak orders W(k, r), r >= 2: antichain inequality fails
    bad = []
    for k in range(1, 6):
        for r in range(2, 5):
            labels = ['%d.%d' % (i, j) for i in range(k) for j in range(r)]
            rel = [(i * r + a, (i + 1) * r + b) for i in range(k - 1) for a in range(r) for b in range(r)]
            P = make(labels, rel)
            if not antichain_witness(P):
                bad.append((k, r))
    check('weak orders W(k, r) with r >= 2 fail the antichain inequality (k <= 5, r <= 4)', not bad, str(bad))

    section('Table 1 values: connected posets and the necessary conditions')
    nmax = 6 if quick else 7
    rows, tot = table1(nmax)
    want = [(3, 3, 1, 1, 1, 1), (4, 10, 4, 2, 2, 2), (5, 44, 20, 7, 6, 4), (6, 238, 116, 35, 23, 16),
            (7, 1650, 814, 229, 132, 70)][:nmax - 2]
    for r, w in zip(rows, want):
        check('n = %d: %d connected, %d with parity, %d pass parity + antichain + top, %d pass parity + Hall, '
              '%d Langford' % w, r == w, 'computed %s' % (r,))
    if not quick:
        check('... over all 2045 posets with 7 elements', tot[7] == 2045, str(tot[7]))
        # every Langford poset with <= 7 elements has height >= 3 and every maximal element tops a 3-chain
    by = all_posets(nmax)
    rec = {}
    for n in range(1, nmax + 1):
        for up in by[n]:
            P = Poset([str(i) for i in range(n)], up)
            if components(P) != 1 or not parity(P) or not has_sequence(P):
                continue
            key = 'n<=5' if n <= 5 else 'n=%d' % n
            c = reconstruction_class(P)
            rec.setdefault(key, {}).setdefault(c, 0)
            rec[key][c] += 1
    want = {'n<=5': {'r1': 7}, 'n=6': {'r1': 14, 'r2': 1, 'iso': 1},
            'n=7': {'r1': 46, 'r2': 10, 'determined': 5, 'iso': 7, 'noniso': 2}}
    for key in sorted(rec):
        check('Table 3 values, connected Langford posets with %s: %s' % (key, want[key]), rec[key] == want[key],
              'computed %s' % rec[key])

    section('Constructions: ordinal sums, spiders, trees')
    tmax = 8 if quick else 10
    rows, up_shapes, extra = table2(tmax)
    want = [(3, 1, 1, 1), (4, 2, 2, 1), (5, 4, 3, 0), (6, 9, 6, 0), (7, 24, 17, 1), (8, 58, 35, 2), (9, 141, 87, 1),
            (10, 355, 207, 1)][:tmax - 2]
    check('Table 2 values, rooted trees n = 3..%d: parity / Langford down-trees / Langford up-trees = %s'
          % (tmax, [w[1:] for w in want]), rows == want, 'computed %s' % [r[1:] for r in rows])
    check('every Langford up-tree with <= %d vertices has at most two leaves' % tmax, up_shapes)
    check('for each n <= %d at most three up-trees satisfy the Hall-type inequality without being Langford' % tmax,
          max(extra) <= 3, str(extra))
    bad = []
    for p in range(1, 7):
        for q in range(p, 7):
            want_ = (p % 4 in (0, 1)) != (q % 4 in (0, 1))
            if has_sequence(spider([p, q])) != want_:
                bad.append((p, q))
    check('spider S(p, q) is Langford iff exactly one of p, q is 0 or 1 (mod 4), p, q <= 6', not bad, str(bad))
    S113 = spider([1, 1, 3])
    check('S(1, 1, 3) satisfies parity and the Hall-type inequality but is not Langford',
          parity(S113) and not hall_witness(S113) and not has_sequence(S113))
    S12 = spider([1, 2])
    kmax = 11 if quick else 15
    bad, good = [], []
    for k in range(1, kmax + 1):
        P = ordinal_sum(S12, chain(k))
        if parity(P):
            good.append(k)
            if not has_sequence(P):
                bad.append(k)
    check('S(1, 2) (+) C_k is Langford for every k <= %d with the parity condition (k = %s)'
          % (kmax, ', '.join(map(str, good))), not bad and {3, 4, 7, 8} <= set(good), str(bad))
    bad = []
    for base in (chain(3), chain(4)):
        p = base.n
        for k in range(2 * p + 3, 2 * p + 7):
            P = ordinal_sum(base, chain(k))
            if parity(P) != (k % 4 in ((0, 3) if p % 2 == 0 else (0, 1))):
                bad.append((p, k, 'parity'))
            if parity(P) and not has_sequence(P):
                bad.append((p, k))
    check('P (+) C_k for P = C_3, C_4 and 2p + 3 <= k <= 2p + 6: parity is the Simpson condition, and a sequence '
          'exists whenever it holds', not bad, str(bad))

    section('Divisor lattices')
    bad = []
    seen = set()
    for N in range(2, 20001):
        ex = tuple(sorted((e for _, e in factor(N)), reverse=True))
        if ex in seen:
            continue
        P = div_lattice(N)
        if P.n > (15 if quick else 16):
            continue
        seen.add(ex)
        par = any(((a + 2) * (a + 1) // 2) % 2 == 0 for a in ex)
        if par != parity(P):
            bad.append(('parity', N))
        if len(ex) >= 3 and not antichain_witness(P):
            bad.append(('three primes', N))
        if not par or len(ex) >= 3:
            continue
        expected = (len(ex) == 1) or (ex[1] == 1 and ex[0] >= 3) or (ex[1] == 2 and ex[0] >= 3)
        if ex[1:] and ex[1] >= 3:
            expected = False
        if div_has(N) != expected:
            bad.append(('search', N))
    check('every exponent pattern with at most 16 divisors: parity, three primes excluded by antichains, and '
          'D(N) Langford exactly for p^a, p^a q (a >= 3) and p^a q^2 (a >= 3) [%d patterns]' % len(seen), not bad,
          str(bad))
    if quick:
        check('D(12), D(36) (p^2 q, p^2 q^2) have no Langford sequence', not any(div_has(N) for N in (12, 36)))
    else:
        check('D(12), D(36), D(216) (p^2 q, p^2 q^2, p^3 q^3) have no Langford sequence',
              not any(div_has(N) for N in (12, 36, 216)))
    D216 = div_lattice(216)
    check('p^3 q^3 satisfies all necessary conditions', obstruction(D216) is None)
    P5 = div_lattice(2 ** 5 * 3 ** 3)
    check('p^5 q^3: the antichain {p^3 q^3, p^4 q^2, p^5 q} has weight 49 > 48; p^6 q^6: weight 125 > 98',
          sum(P5.d[P5.labels.index(str(v))] + 2 for v in (8 * 27, 16 * 9, 32 * 3)) == 49 and 2 * P5.n == 48
          and sum((7 - j) * (3 + j) + 2 for j in range(5)) == 125 and 2 * 49 == 98)
    Q = {4: "4 2 3 4' 2 4 3 1' 3' 2' 1' 1 4' 1 2' 3'",
         7: "7 5 6 2 7' 4 2 5 7 6 4 3 5' 6' 3' 3 4' 2' 1 7' 1 3' 2' 5' 1' 4' 6' 1'",
         8: "8 6 7 2 8' 5 2 4 6 8 7 5 4 3 7' 6' 4' 3 1 5' 1 8' 2' 1' 3' 4' 1' 2' 6' 7' 5' 3'",
         11: "11 9 10 6 4 8 1 7 1 4 6 9 11 10 8 7 5 3 11' 10' 8' 3 5 9' 3' 4' 6' 5' 7' 2 2' 3' 2 1' 4' 2' 1' 8' 5' 6' "
             "10' 11' 9' 7'"}
    ok = True
    for m, s in Q.items():
        P = div_lattice(2 ** (m - 1) * 3)
        w = [P.labels.index(str(2 ** (int(t.rstrip("'")) - 1) * (3 if t.endswith("'") else 1))) for t in s.split()]
        ok = ok and judge(P, w)
    check("the quoted sequences of D(p^a q) for m = a + 1 = 4, 7, 8, 11 are Langford sequences", ok)
    bad = []
    for m in range(7, 2001):
        if not ((m % 4 == 0 and m >= 8) or m % 4 == 3):
            continue
        L = lemma_block_positions(m)
        allpos = [p for ij in L.values() for p in ij]
        if sorted(allpos) != list(range(1, 2 * m + 7)):
            bad.append(m)
            continue
        if any(j - i - 1 != (2 * k if t == 't' else k) for (t, k), (i, j) in L.items()):
            bad.append(m)
            continue
        for jb in (2, 3):
            for k in range(1, jb):
                (a, b), (c, d) = L[('b', jb)], L[('t', k)]
                if not (b < c or d < a):
                    bad.append(m)
    check('the block lemma for {t_1..t_m, b_1, b_2, b_3}: positions, distances and disjoint windows, all '
          'admissible m <= 2000', not bad, str(bad[:5]))
    # the construction of the theorem for p^a q: defect-5 block for b_4..b_m, then the t-block
    mmax = 20 if quick else 24
    bad, built = [], []
    for m in range(12, mmax + 1):
        if m % 4 not in (0, 3):
            continue
        P = div_lattice(2 ** (m - 1) * 3)
        lab = lambda j, top: P.labels.index(str(2 ** (j - 1) * (3 if top else 1)))
        blk = defect_langford(5, m - 3)
        if blk is None:
            bad.append(m)
            continue
        w1 = [lab(4 + v, False) for v in blk]       # chain element v corresponds to b_{4+v}
        w2 = [None] * (2 * m + 6)
        for (t, k), (i, j) in lemma_block_positions(m).items():
            w2[i - 1] = w2[j - 1] = lab(k, t == 't')
        if not judge(P, w1 + w2):
            bad.append(m)
        built.append(m)
    check('D(p^a q), m = a + 1 in 12..%d with m = 0, 3 (mod 4): a defect-5 block followed by the t-block is a '
          'Langford sequence' % mmax, not bad and built, 'm = %s' % built)
    T4 = {54: 12, 108: 10, 324: 2} if quick else {54: 12, 108: 10, 324: 2, 1458: 5544}
    for N, c in T4.items():
        cnt, found = solve(div_lattice(N), keep=c)
        extra_ok = True
        if N != 324:
            Pn = div_lattice(N)
            extra_ok = any(len(consistent_posets(Pn, [s], cap=2)) == 1 for s in found)
        check('Table 4 values: D(%d) has %d Langford sequences (%d up to reversal)%s' % (N, c, c // 2, ', and one of them alone '
              'determines the poset' if N != 324 else ''), cnt == c and extra_ok, str(cnt))
    print('INFO  not rerun here: D(972) (44 sequences up to reversal, reconstruction number 2) and the '
          'non-existence for D(432) = p^4 q^3 (both are long searches)')
    D324 = div_lattice(324)
    s324 = '162 81 3 324 27 3 9 81 54 27 9 162 108 2 18 6 2 54 36 324 6 18 12 4 1 108 1 4 36 12'
    cnt, found = solve(D324, keep=2)
    check('the sequence quoted for D(324) is one of its two sequences', parse(D324, s324) in found)
    ix = lambda v: D324.labels.index(str(v))
    variants = []
    for a, b in (((1, 0),) if quick else ((1, 0), (0, 1), (1, 1))):
        up = list(D324.up)
        if a:
            up[ix(2)] &= ~(1 << ix(4))
            up[ix(3)] |= 1 << ix(4)
        if b:
            up[ix(6)] &= ~(1 << ix(12))
            up[ix(9)] |= 1 << ix(12)
        V = Poset(D324.labels, up)
        trans = all(not (V.up[x] >> y & 1) or (V.up[y] & ~V.up[x]) == 0 for x in range(V.n) for y in range(V.n))
        variants.append((V, trans))
    ok = all(t and V.d == D324.d and sorted(map(tuple, solve(V, keep=4)[1])) == sorted(map(tuple, found))
             and not isomorphic(V, D324) for V, t in variants)
    check('three other posets (4 above 3 instead of 2; 12 above 9 instead of 6; both) have the same two '
          'sequences, none is isomorphic to D(324), and the first is a lattice%s' % (' (quick: the first only)' if quick else ''),
          ok and is_lattice(variants[0][0]))
    # the multiset {tau(e)} determines the exponents
    pats = {}
    clash = []
    for parts_ in exponent_patterns(240):
        key = tuple(sorted(div_lattice_d(parts_)))
        if key in pats:
            clash.append((pats[key], parts_))
        pats[key] = parts_
    check('the multiset {tau(e) : e | N} determines the exponents of N (every pattern with tau(N) <= 240)',
          not clash, '%d patterns, %s' % (len(pats), clash[:2]))

    section('Reconstruction: chains and twins')
    bad = []
    by7 = all_posets(5 if quick else 6)
    for n, ups in by7.items():
        for up in ups:
            P = Poset([str(i) for i in range(n)], up)
            is_chain = all(P.comp[x] == (1 << n) - 1 for x in range(n))
            if is_chain != (sorted(P.d) == list(range(1, n + 1))):
                bad.append(n)
    check('a poset is a chain iff {d(x)} = {1, ..., n} (all posets with <= %d elements)' % max(by7), not bad)
    lab = list('abcdefg')
    base = [(1, 2), (2, 6), (4, 5), (5, 6), (3, 4)]
    P = make(lab, base + [(0, 4), (1, 3)])
    Qp = make(lab, base + [(0, 3), (1, 4)])
    cP, fP = solve(P, keep=10)
    cQ, fQ = solve(Qp, keep=10)
    quoted = ['bcbgceafadegdf', 'cgbcbdefdgaeaf', 'cgbcbfaeagdfed']
    qs = [[lab.index(ch) for ch in s] for s in quoted]
    check('the two seven-element posets: d = (1, 1, 2, 2, 4, 5, 7), six sequences each, the same six (the three '
          'quoted and their reverses), and not isomorphic',
          P.d == [1, 1, 2, 2, 4, 5, 7] == Qp.d and cP == cQ == 6 and sorted(fP) == sorted(fQ)
          and sorted(fP) == sorted(qs + [s[::-1] for s in qs]) and not isomorphic(P, Qp))


def div_lattice_d(ex):
    """Multiset of tau(e) over the divisors e of a number with exponents ex."""
    out = [1]
    for a in ex:
        out = [t * (j + 1) for t in out for j in range(a + 1)]
    return out


def exponent_patterns(max_tau):
    """All non-increasing exponent tuples (a_1 >= a_2 >= ... >= 1) with prod (a_i + 1) <= max_tau."""
    out = []

    def rec(mx, tau_so_far, acc):
        if acc:
            out.append(tuple(acc))
        for a in range(mx, 0, -1):
            if tau_so_far * (a + 1) <= max_tau:
                rec(a, tau_so_far * (a + 1), acc + [a])
    rec(max_tau, 1, [])
    return out


def random_poset(n, rng):
    rel = [(a, b) for a in range(n) for b in range(a + 1, n) if rng.random() < 0.4]
    return make([str(i) for i in range(n)], rel)


def main():
    run('--quick' in sys.argv)
    el = time.time() - T0
    print('\n%d checks, %d passed, %d failed, %.0f s' % (len(RESULTS), sum(RESULTS), len(RESULTS) - sum(RESULTS), el))
    return 0 if all(RESULTS) else 1


if __name__ == '__main__':
    sys.exit(main())
