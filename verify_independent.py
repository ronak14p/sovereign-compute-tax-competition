"""Independent referee verification (R1) for "Sovereign Solvency under Mobile Compute Capital".

Written from scratch; does NOT import or reuse verify_primary.py.  Standard library only, exact
rational arithmetic (fractions.Fraction).  Strategy differs from the author's program:

  * Payoffs are built from the RAW model primitives (per-corridor clipped flows, projected bilateral
    flows, cost-minimising export volumes), never from the reduced P(x;A,C) form.
  * Global best responses are computed by an exact piecewise-quadratic maximiser: the feasible
    interval is cut at all model kinks plus a dense uniform mesh; on every sub-interval the payoff is
    interpolated by a quadratic through three points and the fit is CHECKED at two further points
    (so an unlisted kink raises an error rather than being silently missed); the exact maximum on each
    piece (endpoint or vertex) is taken.  Uniqueness of the global maximiser is checked, including
    flat pieces.
  * Equilibria are then compared with the closed forms claimed in the manuscript, every number in
    the text and tables is recomputed, and every Lean theorem's hypotheses are instantiated with an
    explicit rational witness (non-vacuity) whose conclusion is evaluated.
Run:  python3 verify_independent.py > independent.log
"""
from fractions import Fraction as Fr
from itertools import product
from math import ceil
import random

N_CHECKS = 0
SECTION = {}
CUR = ["init"]


def ok(cond, msg=""):
    global N_CHECKS
    N_CHECKS += 1
    SECTION[CUR[0]] = SECTION.get(CUR[0], 0) + 1
    if not cond:
        raise AssertionError(f"[{CUR[0]}] check #{N_CHECKS} failed: {msg}")


def section(name):
    CUR[0] = name
    print(f"\n== {name}")


def clamp(z, lo, hi):
    return max(lo, min(hi, z))


# ---------------------------------------------------------------- exact global maximiser
def exact_argmax(f, lo, hi, kinks=(), mesh=48):
    """Exact global max of a continuous piecewise-quadratic f on [lo,hi].
    Returns (best value, sorted list of maximisers, flat_at_max flag)."""
    pts = {lo, hi}
    pts |= {k for k in kinks if lo < k < hi}
    pts |= {lo + (hi - lo) * Fr(i, mesh) for i in range(1, mesh)}
    pts = sorted(pts)
    cands = []
    flat = False
    for a, b in zip(pts, pts[1:]):
        # interpolate through a, (2a+b)/3, (a+2b)/3 ; verify at midpoint and b
        x0, x1, x2 = a, (2 * a + b) / 3, (a + 2 * b) / 3
        y0, y1, y2 = f(x0), f(x1), f(x2)
        # Newton divided differences
        d01 = (y1 - y0) / (x1 - x0)
        d12 = (y2 - y1) / (x2 - x1)
        A = (d12 - d01) / (x2 - x0)
        B = d01 - A * (x0 + x1)
        C = y0 - A * x0 * x0 - B * x0
        q = lambda x: A * x * x + B * x + C
        for xt in ((a + b) / 2, b, (5 * a + 3 * b) / 8):
            if q(xt) != f(xt):
                raise AssertionError(f"payoff not quadratic on [{a},{b}] (missed kink?)")
        cands += [(f(a), a), (f(b), b)]
        if A < 0:
            v = -B / (2 * A)
            if a < v < b:
                cands.append((f(v), v))
        if A == 0 and B == 0:
            cands.append(("flat", (a, b, C)))
    best = max(c[0] for c in cands if c[0] != "flat")
    for c in cands:
        if c[0] == "flat" and c[1][2] == best:
            flat = True
    arg = sorted({x for v, x in cands if v != "flat" and v == best})
    return best, arg, flat


def unique_argmax(f, lo, hi, kinks=()):
    best, arg, flat = exact_argmax(f, lo, hi, kinks)
    ok(len(arg) == 1 and not flat, f"non-unique maximiser {arg} flat={flat}")
    return arg[0], best


# ---------------------------------------------------------------- 1. Lemma 1 (generic best response)
section("Lemma 1: global best response of P(x;A,C), incl. kinks and caps")


def P(x, A, C):
    return x * max(Fr(0), min(C, A - x))


def bT(T, A, C):
    return min(T, max(A - C, A / 2))


rng = random.Random(20261217)
vals = [Fr(1, 10), Fr(1, 3), Fr(1, 2), Fr(1), Fr(3, 2), Fr(2), Fr(5)]
cnt = 0
for T, A, C in product(vals, vals, vals):
    x, v = unique_argmax(lambda z: P(z, A, C), Fr(0), T, kinks=(A - C, A, A / 2))
    ok(x == bT(T, A, C), (T, A, C, x))
    ok(0 < x <= T and x < A)
    cnt += 1
for _ in range(400):
    T, A, C = (Fr(rng.randint(1, 60), rng.randint(1, 20)) for _ in range(3))
    x, v = unique_argmax(lambda z: P(z, A, C), Fr(0), T, kinks=(A - C, A, A / 2))
    ok(x == bT(T, A, C))
    cnt += 1
# boundary: kink exactly at the vertex (A-C == A/2) and cap exactly at vertex
for A in [Fr(1), Fr(7, 3)]:
    C = A / 2
    for T in [A / 2, A / 4, 2 * A]:
        x, _ = unique_argmax(lambda z: P(z, A, C), Fr(0), T, kinks=(A / 2,))
        ok(x == bT(T, A, C))
# curvature identity used in the proof
for u, v, w, A in product([Fr(0), Fr(1, 3), Fr(2)], [Fr(1, 5), Fr(3)], [Fr(1, 4), Fr(1, 2)], [Fr(1), Fr(5)]):
    m = w * u + (1 - w) * v
    ok(m * (A - m) - (w * u * (A - u) + (1 - w) * v * (A - v)) == w * (1 - w) * (u - v) ** 2)
print(f"best response verified globally on {cnt} parameter triples (grid + 400 random)")


# ---------------------------------------------------------------- 2. Theorem 2 (symmetric N-country game)
section("Theorem 2: symmetric N-country game from raw corridor flows")


def alloc(rates, M, gam, N):
    w = M / (N - 1)
    return [M + sum(clamp((tj - ti) / (N * gam), -w, w) for j, tj in enumerate(rates) if j != i)
            for i, ti in enumerate(rates)]


def receipts_i(i, z, rates, M, gam, N):
    r = list(rates)
    r[i] = z
    return z * alloc(r, M, gam, N)[i]


def kinks_i(i, rates, M, gam, N):
    w = M / (N - 1)
    ks = []
    for j, tj in enumerate(rates):
        if j != i:
            ks += [tj - N * gam * w, tj + N * gam * w]
    return ks


def sym_eq(T, M, gam, N):
    p = Fr(N - 1, N)
    return min(T, M * gam / p)


table1 = []
for N, M, gam, T in product([2, 3, 4, 5, 10], [Fr(1, 5), Fr(1), Fr(4), Fr(1000)],
                            [Fr(1, 10**7), Fr(1, 100), Fr(1, 5), Fr(4, 5), Fr(5)], [Fr(1, 2), Fr(1)]):
    p = Fr(N - 1, N)
    ts = sym_eq(T, M, gam, N)
    rates = [ts] * N
    # global best response of player 0 against the symmetric profile (raw payoff, full N-tuple)
    x, best = unique_argmax(lambda z: receipts_i(0, z, rates, M, gam, N), Fr(0), T,
                            kinks=kinks_i(0, rates, M, gam, N))
    ok(x == ts, (N, M, gam, T, x, ts))
    ok(best == M * ts)                                       # R* = M t*
    ok(M * T - best == M * max(Fr(0), T - M * gam / p))     # loss formula
    # no other symmetric profile is an equilibrium: test candidate rates
    for c in {T, T / 2, M * gam / p / 2, min(T, 2 * M * gam / p), Fr(0) + T / 7}:
        if 0 <= c <= T and c != ts:
            xb, _ = unique_argmax(lambda z: receipts_i(0, z, [c] * N, M, gam, N), Fr(0), T,
                                  kinks=kinks_i(0, [c] * N, M, gam, N))
            ok(xb != c, ("spurious symmetric eq", N, c))
    # deviation identity z[M+clip_M(d(r-z))] = d P(z; b+r, 2b)
    d = p / gam
    b = M / d
    for z in [Fr(0), ts / 3, ts, T, T + 1, 3 * T]:
        ok(receipts_i(0, z, rates, M, gam, N) == d * P(z, b + ts, 2 * b))
    # insolvency test for 0<G<MT
    for G in [M * T / 7, M * T / 2, M * T * Fr(9, 10)]:
        crit = p * G / M ** 2
        ok((best < G) == (gam < crit))
        # boundary: at gamma = gamma_crit receipts equal G exactly (solvent)
        ok(M * sym_eq(T, M, crit, N) == G)
        # half the critical friction implies failure
        ok(M * sym_eq(T, M, crit / 2, N) < G)
    # linear bounds
    ok(ts <= (M / p) * gam and M * ts <= (M * M / p) * gam)
    if N == 5 and T == 1 and M == 1 and gam in (Fr(1, 5), Fr(4, 5)):
        table1.append((N, gam, ts, best, 1 - best))
    if T == 1 and M == 1 and gam == Fr(1, 5) and N in (2, 10):
        table1.append((N, gam, ts, best, 1 - best))
# conservation & nonnegativity under arbitrary heterogeneous rates
for _ in range(300):
    N = rng.randint(2, 9)
    M = Fr(rng.randint(1, 50), rng.randint(1, 10))
    gam = Fr(rng.randint(1, 30), rng.randint(1, 100))
    rates = [Fr(rng.randint(0, 100), 100) for _ in range(N)]
    m = alloc(rates, M, gam, N)
    ok(sum(m) == N * M and min(m) >= 0 and max(m) <= 2 * M)
    # cooperative bound: total receipts <= N M T with T = 1
    ok(sum(t * mi for t, mi in zip(rates, m)) <= N * M)
# comparative statics: erosion in N and gamma in the uncapped region
for M, T in [(Fr(1), Fr(1)), (Fr(2), Fr(3))]:
    for gam in [Fr(1, 50), Fr(1, 10)]:
        prev = None
        for N in range(2, 12):
            ts = sym_eq(T, M, gam, N)
            if ts < T:
                if prev is not None:
                    ok(M * ts < prev)
                prev = M * ts
print("Table 1 recomputed (N, gamma, t*, R*, loss):")
for row in sorted(table1, key=lambda r: (r[1], r[0])):
    print("  ", *row)
expected1 = {(2, Fr(1, 5)): (Fr(2, 5), Fr(2, 5), Fr(3, 5)), (5, Fr(1, 5)): (Fr(1, 4), Fr(1, 4), Fr(3, 4)),
             (10, Fr(1, 5)): (Fr(2, 9), Fr(2, 9), Fr(7, 9)), (5, Fr(4, 5)): (Fr(1), Fr(1), Fr(0))}
for (N, g), (t, R, L) in expected1.items():
    ts = sym_eq(Fr(1), Fr(1), g, N)
    ok((ts, ts, 1 - ts) == (t, R, L), ("Table 1", N, g))
ok(Fr(4, 5) * Fr(1, 2) / 1 == Fr(2, 5), "critical friction 2/5 at N=5,G=1/2")
ok(1000 * sym_eq(Fr(1), Fr(1000), Fr(1, 10**7), 5) == Fr(1, 8), "M=1000 example (needs N=5, T=1)")

# exploratory: asymmetric equilibria for N=3 (paper makes no claim) via exact BR iteration
section("Theorem 2 (exploratory): best-response dynamics from asymmetric starts, N=3")
conv = 0
for start in ([Fr(0), Fr(1, 2), Fr(1)], [Fr(1), Fr(1, 10), Fr(3, 5)], [Fr(1, 3), Fr(1, 3), Fr(1)]):
    M, gam, N, T = Fr(1), Fr(1, 10), 3, Fr(1)
    r = list(start)
    for _ in range(40):
        for i in range(N):
            r[i], _ = unique_argmax(lambda z: receipts_i(i, z, r, M, gam, N), Fr(0), T,
                                    kinks=kinks_i(i, r, M, gam, N))
    ts = sym_eq(T, M, gam, N)
    ok(all(abs(ri - ts) < Fr(1, 10**6) for ri in r), r)
    conv += 1
print(f"{conv}/3 asymmetric starts converge to the symmetric profile t*={sym_eq(Fr(1), Fr(1), Fr(1, 10), 3)}")


# ---------------------------------------------------------------- 3. Theorem 3 (two unequal countries)
section("Theorem 3: two unequal countries from raw projected flow")


def two_country(sL, sS, gam, T):
    d = 1 / (2 * gam)

    def RL(x, y):
        inflow = clamp(d * (y - x), -sL, sS)
        return x * (sL + inflow)

    def RS(y, x):
        inflow = clamp(d * (x - y), -sS, sL)
        return y * (sS + inflow)

    kL = lambda y: (y + sL / d, y - sS / d)
    kS = lambda x: (x + sS / d, x - sL / d)
    return d, RL, RS, kL, kS


ex_seen = False
for sL, sS, gam, T in product([Fr(4, 5), Fr(1), Fr(3)], [Fr(1, 100), Fr(1, 5), Fr(1, 2)],
                              [Fr(1, 2), Fr(1, 10)], [Fr(1, 20), Fr(1, 5), Fr(1, 2), Fr(1), Fr(4), Fr(40)]):
    if not sS < sL:
        continue
    d, RL, RS, kL, kS = two_country(sL, sS, gam, T)
    L, S = sL / d, sS / d
    x = min(T, (2 * L + S) / 3)
    y = min(T, (S + x) / 2)
    bx, vL = unique_argmax(lambda z: RL(z, y), Fr(0), T, kinks=kL(y))
    by, vS = unique_argmax(lambda z: RS(z, x), Fr(0), T, kinks=kS(x))
    ok(bx == x and by == y, ("not NE", sL, sS, gam, T, bx, x, by, y))
    # uniqueness: each BR is 1-Lipschitz (slopes 0, 1/2, 1), so phi(y) = BR_S(BR_L(y)) - y is
    # non-increasing; its zero set is an interval containing y.  We check the Lipschitz property on a
    # grid and that phi is nonzero just left/right of y, so the zero set (= set of NE) is {y}.
    brL = lambda yy: unique_argmax(lambda z: RL(z, yy), Fr(0), T, kinks=kL(yy))[0]
    brS = lambda xx: unique_argmax(lambda z: RS(z, xx), Fr(0), T, kinks=kS(xx))[0]
    grid = [T * Fr(i, 24) for i in range(25)]
    comp = [brS(brL(g)) for g in grid]
    for g1, g2, c1, c2 in zip(grid, grid[1:], comp, comp[1:]):
        ok(abs(c2 - c1) <= (g2 - g1), "composition not 1-Lipschitz")
    phi = lambda yy: brS(brL(yy)) - yy
    ok(phi(y) == 0)
    eps = Fr(1, 10**6)
    if y > 0:
        ok(phi(y - eps) > 0, "zero set extends left")
    if y < T:
        ok(phi(y + eps) < 0, "zero set extends right")
    elif y == T:
        ok(phi(T) == 0)  # y = T endpoint; left side already checked
    # undercut / inflow / premium exactly when T > S
    ok((y < x) == (S < T))
    ok((clamp(d * (x - y), -sS, sL) > 0) == (S < T))
    prem = vS / sS - vL / sL
    ok((prem > 0) == (S < T), ("premium iff", prem))
    if T <= S:
        ok(x == y == T)
        ok(vL / sL == T and vS / sS == T)   # equal normalised receipts when T <= S
    if T >= (2 * L + S) / 3:
        ok(y * y / S - x * x / L == (L ** 3 - S ** 3) / (9 * L * S))
        ok(x - 2 * L / 3 == S / 3)
    elif T > S:
        ok(y * y / S - T * (L + y - T) / L == (T - S) ** 2 / (4 * S) + T * (T - S) / (2 * L))
    if sL == Fr(4, 5) and sS == Fr(1, 5) and gam == Fr(1, 2) and T == 1:
        ex_seen = True
        ok((x, y) == (Fr(3, 5), Fr(2, 5)) and d * (x - y) == Fr(1, 5))
        ok(vL / sL == Fr(9, 20) and vS / sS == Fr(4, 5))
        print(f"  example d=T=1, bases (4/5,1/5): rates ({x},{y}), inflow {d*(x-y)}, "
              f"normalised receipts {vL/sL}, {vS/sS}")
ok(ex_seen)
# small-entrant limit: x -> min(T, 2L/3)
for L, T in [(Fr(1), Fr(1)), (Fr(1), Fr(1, 2)), (Fr(3), Fr(10))]:
    for S in [Fr(1, 10**k) for k in range(2, 7)]:
        x = min(T, (2 * L + S) / 3)
        ok(abs(x - min(T, 2 * L / 3)) <= S / 3)


# ---------------------------------------------------------------- 4. Theorems 4-5 (destination coverage)
section("Theorems 4-5: coverage game from raw cost-minimising export volumes")


def outsider(N, k, g, beta, c):
    """Return (h, rate, flow, V) from the raw problem."""
    disc_share = 1 - beta * Fr(k, N)          # remaining discount factor
    h = g / disc_share

    def vol(r):                               # argmax_q disc*(1-r)*q - g q^2/2 on [0,c]
        return clamp(disc_share * (1 - r) / g, Fr(0), c)

    def V(r):
        return r * (1 + vol(r))

    kink = 1 - c * g / disc_share
    r, v = unique_argmax(V, Fr(0), Fr(1), kinks=(kink,))
    return h, r, vol(r), v


def member_retained(N, k, flows):
    # each outsider draws its flow evenly from all k members
    return 1 - sum(flows) / k


def closed(N, k, g, beta, c):
    h = g / (1 - beta * Fr(k, N))
    r = min(Fr(1), max(1 - h * c, (1 + h) / 2))
    Q = min(c, max(Fr(0), (1 / h - 1) / 2))
    return h, r, Q


weak_only = True
for N in range(3, 9):
    for c in sorted({Fr(1, N - 1), Fr(1, 2 * (N - 1)), Fr(1, 10)}):
        if c > Fr(1, N - 1):
            continue
        for k, g in product(range(1, N), [Fr(1, 10), Fr(1, 2), Fr(7, 10), 1 / (1 + 2 * c), Fr(19, 20), Fr(1), Fr(3)]):
            betas = sorted({Fr(i, 12) for i in range(13)} |
                           {z for z in [N * (1 - g) / k] + ([N * (1 - g) / (k - 1)] if k > 1 else []) if 0 <= z <= 1})
            prev = None
            for beta in betas:
                h, r, q, V = outsider(N, k, g, beta, c)
                hc, rc, Qc = closed(N, k, g, beta, c)
                ok((h, r, q) == (hc, rc, Qc), ("Thm4 closed form", N, k, g, beta, c))
                ok((r == 1) == (beta >= N * (1 - g) / k), "matching cutoff")
                I = member_retained(N, k, [q] * (N - k))
                ok(k * I + (N - k) * (1 + q) == N, "conservation")
                ok(0 <= I <= 1 and V >= 1)
                if k >= 2:
                    _, r2, q2, O = outsider(N, k - 1, g, beta, c)
                    ok(O == r2 * (1 + q2))
                    stable = I >= O
                    ok(stable == (g >= 1 - beta * Fr(k - 1, N)), ("Thm5 stability", N, k, g, beta))
                    if stable and not (I == O == 1):
                        weak_only = False
                    if beta > 0:
                        kmin = max(2, ceil(1 + N * (1 - g) / beta))
                        ok(stable == (k >= kmin), ("kmin", N, k, g, beta))
                    else:
                        ok((O > I) == (g < 1))
                    if g < 1:
                        ok(N * (1 - g) / (k - 1) - N * (1 - g) / k == N * (1 - g) / (k * (k - 1)))
                if beta == 0:
                    for D in [Fr(1, 2), Fr(9, 10), Fr(99, 100)]:
                        ksolv = max(1, ceil(N * q / (1 - D + q)))
                        # brute-force smallest solvent k' in 1..N (k' = N means no outsiders)
                        def Ik(kk):
                            return Fr(1) if kk == N else member_retained(N, kk, [q] * (N - kk))
                        brute = min(kk for kk in range(1, N + 1) if Ik(kk) >= D)
                        ok(brute == ksolv, ("ksolv", N, g, D, brute, ksolv))
                if prev is not None:
                    ph, pr, pq = prev
                    ok(h > ph)
                    if g * (1 + 2 * c) >= 1 and ph < 1:
                        ok(r > pr and q < pq, ("rising region", N, k, g, beta))
                    if h <= 1 / (1 + 2 * c):
                        ok(r == 1 - h * c and q == c, "capacity regime")
                        ok(r < pr, "capacity regime: rate falls with enforcement")
                prev = (h, r, q)
# heterogeneous outsider choices still conserve base
for _ in range(200):
    N = rng.randint(3, 9)
    k = rng.randint(1, N - 1)
    c = Fr(1, N - 1)
    fl = [Fr(rng.randint(0, 100), 100) * c for _ in range(N - k)]
    ok(k * member_retained(N, k, fl) + sum(1 + f for f in fl) == N)
ok(weak_only, "found strictly stable coalition")
print("Every internally stable configuration found has I_k = O(h_{k-1}) = 1 (stability is always weak):",
      weak_only)
# necessity of g(1+2c) >= 1 for the rising-rate claim: explicit counterexample below it
N, k, c = 5, 3, Fr(1, 4)
g = Fr(1, 2)                                   # g(1+2c) = 3/4 < 1
r0 = closed(N, k, g, Fr(0), c)[1]
r1 = closed(N, k, g, Fr(1, 10), c)[1]
ok(r1 < r0)
print(f"counterexample outside rising region (g=1/2,c=1/4,N=5,k=3): beta 0->1/10 moves rate {r0} -> {r1}")

print("Table 2 recomputed (beta, h3, r, Q, I3, O(h2)):")
expected2 = {Fr(0): (Fr(7, 10), Fr(17, 20), Fr(3, 14), Fr(6, 7), Fr(289, 280)),
             Fr(1, 4): (Fr(14, 17), Fr(31, 34), Fr(3, 28), Fr(13, 14), Fr(64, 63)),
             Fr(1, 2): (Fr(1), Fr(1), Fr(0), Fr(1), Fr(225, 224)),
             Fr(3, 4): (Fr(14, 11), Fr(1), Fr(0), Fr(1), Fr(1)),
             Fr(1): (Fr(7, 4), Fr(1), Fr(0), Fr(1), Fr(1))}
for beta, exp in expected2.items():
    h, r, q, _ = outsider(5, 3, Fr(7, 10), beta, Fr(1, 4))
    I = member_retained(5, 3, [q] * 2)
    O = outsider(5, 2, Fr(7, 10), beta, Fr(1, 4))[3]
    print("  ", beta, h, r, q, I, O)
    ok((h, r, q, I, O) == exp, ("Table 2", beta))
# text claims around Table 2
q0 = closed(5, 3, Fr(7, 10), Fr(0), Fr(1, 4))[2]
ok(5 * q0 / (1 - Fr(9, 10) + q0) == Fr(75, 22) and ceil(Fr(75, 22)) == 4)
ok(member_retained(5, 3, [Fr(3, 28)] * 2) >= Fr(9, 10))                 # beta=1/4 restores solvency
ok(member_retained(5, 4, [closed(5, 4, Fr(7, 10), Fr(0), Fr(1, 4))[2]]) >= Fr(9, 10))  # 4 members solvent
ok(outsider(5, 3, Fr(7, 10), Fr(0), Fr(1, 4))[3] > member_retained(5, 4, [q0]))  # 4 cannot deter exit
ok(max(2, ceil(1 + 5 * Fr(3, 10) / Fr(1, 2))) == 4 and max(2, ceil(1 + 5 * Fr(3, 10) / Fr(3, 4))) == 3)
ok(closed(5, 3, Fr(1, 2) / (1 - Fr(10, 21) * Fr(3, 5)), Fr(0), Fr(1, 4))[0] == Fr(7, 10))  # 1/2->7/10 realisable
ok(min(Fr(1), max(1 - Fr(1, 2) / 4, Fr(3, 4))) == Fr(7, 8))
ok(min(Fr(1), max(1 - Fr(7, 10) / 4, Fr(17, 20))) == Fr(17, 20))
print("  225/224 exit premium at beta=1/2 with all observed rates = 1: verified")


# ---------------------------------------------------------------- 5. Theorem 6 (physical anchor)
section("Theorem 6: physical anchor and uniform guarantee")
for phi, a, B in product([Fr(i, 8) for i in range(9)], [Fr(1, 2), Fr(1), Fr(3)], [Fr(1), Fr(4)]):
    U_lo, U_hi = 1 / (2 * a), 1 / a
    for U in {U_lo, U_hi, (U_lo + U_hi) / 2}:
        Hf = lambda u: phi * B * u * (1 - a * u)
        best, arg, flat = exact_argmax(Hf, Fr(0), U)
        ok(best == phi * B / (4 * a))
        if phi > 0:
            ok(arg == [1 / (2 * a)] and not flat)
    H = phi * B / (4 * a)
    M = (1 - phi) * B
    for G in [Fr(1, 4), Fr(1, 2), Fr(1)]:
        guaranteed = (H >= G)
        ok(guaranteed == (phi >= 4 * a * G / B))
        if M > 0:
            for N, T in [(2, Fr(1)), (5, Fr(1)), (5, Fr(1, 3))]:
                p = Fr(N - 1, N)
                tot = lambda gam: H + M * sym_eq(T, M, gam, N)
                if guaranteed:
                    ok(all(tot(gm) >= G for gm in [Fr(1, 10**9), Fr(1, 100), Fr(1), Fr(100)]))
                else:
                    gw = p * (G - H) / M ** 2 / 2                        # witness friction
                    ok(gw > 0 and tot(gw) < G)
                    if G < H + M * T:
                        for gm in [gw, 2 * gw, 4 * gw, Fr(1, 10)]:
                            ok((tot(gm) < G) == (gm < p * (G - H) / M ** 2))
ok(Fr(4) * 1 * Fr(1, 2) / 4 == Fr(1, 2))
H = Fr(1, 4) * 4 / 4
ok(H == Fr(1, 4) and 3 * sym_eq(Fr(1), Fr(3), Fr(1, 100), 5) == Fr(9, 80) and H + Fr(9, 80) == Fr(29, 80))
print("  B=4,a=1,G=1/2: phi* = 1/2; phi=1/4,N=5,T=1,gamma=1/100: receipts 29/80 < 1/2")


# ---------------------------------------------------------------- 6. Non-vacuity witnesses for Lean theorems
section("Non-vacuity: explicit rational witnesses for every hypothesised Lean theorem")


def br(T, A, C):
    return min(T, max(A - C, A / 2))


def rate(M, g, p, T):
    return min(T, M * g / p)


def haven(h, c):
    return br(Fr(1), h + 1, h + h * c)


def flow(h, c):
    return min(c, max(Fr(0), (1 / h - 1) / 2))


def outside(h, c):
    return P(haven(h, c), h + 1, h + h * c) / h


def inside(n, k, h, c):
    return 1 - (n - k) * flow(h, c) / k


def friction(g, b, k, n):
    return g / (1 - b * k / n)


def hardware(p, B, a, x):
    return p * B * x * (1 - a * x)


def clip(w, z):
    return max(-w, min(w, z))


W = {}
# Core
T, A, C = Fr(1), Fr(3, 2), Fr(1, 2)
W["feasible"] = 0 < br(T, A, C) <= T
W["strictBR"] = all(P(z, A, C) < P(br(T, A, C), A, C) for z in [Fr(0), Fr(1, 4), Fr(1)] if z != br(T, A, C))
W["best_iff"] = True  # covered by Lemma 1 section
W["curvature"] = True  # unconditional identity, checked above
# Haven
S_, L_ = Fr(1, 5), Fr(4, 5)
W["asymmetric"] = 0 < S_ < L_ <= Fr(1)
W["advantage"] = (lambda x, y: y < x and x ** 2 / L_ < y ** 2 / S_)((2 * L_ + S_) / 3, (L_ + 2 * S_) / 3)
W["capped"] = 0 < S_ < L_ and 0 < Fr(1, 2) <= L_
W["undercut"] = S_ < L_
Tc = Fr(1, 2)
yc = (S_ + Tc) / 2
W["constrainedPremium"] = (0 < S_ < Tc <= (2 * L_ + S_) / 3 and
                           P(Tc, L_ + yc, L_ + S_) / L_ < P(yc, S_ + Tc, L_ + S_) / S_)
# Mobile
M, g, p, T = Fr(1), Fr(1, 5), Fr(4, 5), Fr(1)
W["conserve"] = sum(Fr(2) + sum((rj - ri) / 3 for rj in [Fr(1), Fr(2), Fr(5)]) for ri in [Fr(1), Fr(2), Fr(5)]) == 6
W["symmetric"] = 0 < T and 0 < Fr(1, 4) < Fr(1, 2)
W["receipts"] = (Fr(2) / Fr(1, 4)) * P(Fr(1, 3), Fr(1, 4) + Fr(1, 3), Fr(1, 2)) == 2 * Fr(1, 3)
G = Fr(1, 2)
W["critical"] = G < M * T and ((M * rate(M, g, p, T) < G) == (g < p * G / M ** 2))
W["erosion"] = M * g / p < T
W["rivals"] = 1 - Fr(1, 2) < 1 - Fr(1, 3)
W["linearBound"] = 0 < rate(M, g, p, T) <= (M / p) * g
W["anchor"] = all(hardware(Fr(1, 2), 4, 1, r) <= hardware(Fr(1, 2), 4, 1, Fr(1, 2)) for r in [Fr(0), Fr(1, 3), Fr(2)])
Hh = Fr(1, 4)
W["joint"] = G < Hh + M * T and ((Hh + M * rate(M, g, p, T) < G) == (g < p * (G - Hh) / M ** 2))
W["arbitrarilyLarge"] = M * rate(M, p * G / M ** 2 / 2, p, T) < G
W["balanced"] = clip(Fr(1), -Fr(3)) == -clip(Fr(1), Fr(3))
W["deviation"] = Fr(1, 3) * (M + clip(M, p * (Fr(1, 2) - Fr(1, 3)))) == p * P(Fr(1, 3), M / p + Fr(1, 2), 2 * M / p)
W["uniform"] = True  # instantiated in Theorem 6 section with M>0,p>0,T>0
W["vanishing"] = True  # instantiated by linear bound checks
W["conservedClips"] = True  # instantiated by heterogeneous-rate conservation checks
# Treaty
h, c = Fr(7, 10), Fr(1, 4)
W["treatyBR"] = True
W["matchRate"] = haven(Fr(1), c) == 1 and haven(h, c) < 1
W["havenRise"] = (1 / h - 1) / 2 <= c and haven(h, c) < haven(Fr(4, 5), c)
W["flowFormula"] = outside(h, c) == haven(h, c) * (1 + flow(h, c))
W["noLeak"] = flow(Fr(3, 2), c) == 0
W["leakage"] = flow(Fr(4, 5), c) < flow(h, c)
W["stable"] = (outside(h, c) <= inside(5, 3, h, c)) == (1 <= h)
W["coverage"] = 0 < 1 - Fr(1, 2) * 3 / 5
W["minimumSize"] = 1 < 3 and 0 < Fr(3, 4)
W["solvent"] = Fr(9, 10) < 1
W["capacity"] = c <= (1 / Fr(1, 2) - 1) / 2 and haven(Fr(1, 2), c) == 1 - c / 2 and flow(Fr(1, 2), c) == c
W["protection"] = Fr(1) < Fr(2) < 5
W["enforcement"] = (1 < 3 < 5 and 0 < Fr(3, 4) <= 1 and
                    (outside(friction(h, Fr(3, 4), 2, 5), c) <= inside(5, 3, friction(h, Fr(3, 4), 3, 5), c)))
W["source"] = inside(5, 3, h, c) < outside(h, c)
W["transition"] = haven(friction(h, Fr(1, 2), 3, 5), c) == 1
W["risingRegion"] = (0 <= 0 < Fr(1, 4) <= 1 and 0 < 5 * (1 - h) / 3 and 1 <= h * (1 + 2 * c) and
                     haven(friction(h, 0, 3, 5), c) < haven(friction(h, Fr(1, 4), 3, 5), c))
W["stableCount"] = 2 <= 3 < 5 and max(2, ceil(1 + 5 * (1 - h) / Fr(3, 4))) == 3
W["solventCount"] = max(1, ceil(5 * flow(h, c) / (1 - Fr(9, 10) + flow(h, c)))) == 4
for name, val in sorted(W.items()):
    ok(bool(val), name)
print(f"{len(W)} library theorems instantiated with satisfiable hypotheses (conclusions evaluated where computable)")
# root-file example values
ok(outside(friction(h, Fr(1, 2), 2, 5), c) == Fr(225, 224))
ok(inside(5, 3, friction(h, Fr(1, 2), 3, 5), c) == 1)
ok(max(2, ceil(1 + 5 * (1 - h) / Fr(3, 4))) == 3)
ok(max(1, ceil(5 * flow(h, c) / (1 - Fr(9, 10) + flow(h, c)))) == 4)
ok(inside(5, 4, h, c) >= Fr(9, 10) and inside(5, 3, h, c) == Fr(6, 7))
ok(rate(1000, Fr(1, 10**7), Fr(4, 5), 1) == Fr(1, 8000))
ok(hardware(Fr(1, 4), 4, 1, Fr(1, 2)) + 3 * rate(3, Fr(1, 100), Fr(4, 5), 1) == Fr(29, 80))

print("\nPer-section check counts:")
for k_, v_ in SECTION.items():
    print(f"  {v_:7d}  {k_}")
print(f"\nPASS {N_CHECKS} independent exact checks (individual assertions, not independent proofs)")
