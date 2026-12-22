"""Floating-point tests of the statements of the accompanying paper.  Not part of any proof.

Every test returns True if the assertion holds.  The entries with the prefix `false:` are altered
assertions, which are expected to fail; the script stops with an error if one of them is found true.
Writes scripts/hilbert_umd_constants_all_exponents_and_filtrations_verification.json.
"""
import json
import math
from pathlib import Path

import numpy as np

rng = np.random.default_rng(20261222)
out, values = {}, {}


def sign_matrix(n):
    D = np.array([[1.0]])
    for s in range(1, n + 1):
        J = (-1.0) ** s * np.ones_like(D)
        D = np.block([[D, J], [J, D]])
    return D


def sum_matrix(n):
    return np.tril(np.ones((2 ** n, 2 ** n)))


def h_norm(x):
    """Norm of the block sums, for arrays with the coordinates in the last axis."""
    s = 0.0
    while True:
        s = s + np.sum(np.abs(x) ** 2, axis=-1)
        if x.shape[-1] == 1:
            return np.sqrt(s)
        x = x[..., 0::2] + x[..., 1::2]


def transform(f, eps):
    """Transform of the dyadic martingale of f, given as an array with 2^n rows, and its mean."""
    n = int(math.log2(f.shape[0]))
    E = [np.repeat(f.reshape(2 ** k, -1, f.shape[1]).mean(axis=1), 2 ** (n - k), axis=0) for k in range(n + 1)]
    return sum(eps[k] * (E[k + 1] - E[k]) for k in range(n)), E[0]


# 1. The test martingale of the unit vectors in X_n and Y_n.
def test_martingale(n):
    f = np.eye(2 ** n)
    eps = [(-1.0) ** (n - 1 - k) for k in range(n)]
    t, m = transform(f, eps)
    g = (-1.0) ** n * m + t
    return g @ sum_matrix(n).T, g @ sign_matrix(n).T


sq, first, fourth, ymin = {}, {}, {}, {}
for n in range(0, 12):
    s, d = test_martingale(n)
    r = np.abs(np.diag(s))
    sq[n], first[n], fourth[n], ymin[n] = np.mean(r ** 2), np.mean(r), np.mean(r ** 4), np.min(np.abs(d).max(axis=1))
values["mean square of the test values"] = {n: round(v, 6) for n, v in sq.items()}
values["mean of the test values divided by sqrt n"] = {n: round(first[n] / math.sqrt(n), 6) for n in range(1, 12)}


def walk_moments(n):
    """The values of the walk and of the position at all points."""
    w, u = np.array([-1 / 6]), np.array([1.0])
    for _ in range(n):
        w = np.concatenate([-w - 1 / 3, -w + 1 / 3])
        u = np.concatenate([(1 + u) / 2, u / 2])
    return w, u


ok_w = ok_v = ok_4 = True
for n in range(0, 21):
    w, u = walk_moments(n)
    ok_w &= abs(np.mean(w ** 2) - (1 / 36 + n / 9)) < 1e-9
    ok_4 &= np.mean(w ** 4) <= (n + 1) ** 2
    if n < 12:
        v = w - (2 * u / 3 + 1 / 6)
        ok_v &= abs(np.mean(v ** 2) - sq[n]) < 1e-9 and abs(np.mean(np.abs(v)) - first[n]) < 1e-9
out["second moment of the walk is 1/36 + n/9"] = ok_w
out["fourth moment of the walk is at most (n+1)^2"] = ok_4
out["test values are walk minus 2u/3 + 1/6"] = ok_v
out["first moment of the test values is at least sqrt(n)/1944"] = all(first[n] >= math.sqrt(n) / 1944 for n in first)
out["rows of the sign matrix are at least 2n/3"] = all(ymin[n] >= 2 * n / 3 - 1e-9 for n in ymin)
out["false: rows of the sign matrix are at least n"] = all(ymin[n] >= n for n in ymin)
out["false: second moment of the walk is n/3"] = all(abs(np.mean(walk_moments(n)[0] ** 2) - n / 3) < 1e-9 for n in range(1, 8))


# 2. The energy of adjacent intervals.
def hilbert_steps(x, m):
    e = np.arange(m + 1) / m
    lg = np.log(np.abs(x[:, None] - e[None, :]))
    return (lg[:, :-1] - lg[:, 1:]) / math.pi


def nodes(m, q):
    """Nodes graded at the end points of each cell of [0, 1)."""
    t, w = np.polynomial.legendre.leggauss(q)
    t, w = (t + 1) / 2, w / 2
    s, ds = t ** 3 * (10 - 15 * t + 6 * t ** 2), 30 * t ** 2 * (1 - t) ** 2
    x = (np.arange(m)[:, None] + s[None, :]) / m
    return x.ravel(), np.tile(w * ds / m, m), np.repeat(np.arange(m), q)


def energy(n, D=None):
    m = 2 ** n
    x, w, cell = nodes(m, 60)
    row = (sign_matrix(n) if D is None else D)[cell]
    return float(np.sum(w * np.sum(row * hilbert_steps(x, m), axis=1) ** 2))


en = {n: energy(n) for n in range(0, 9)}
gain = 16 / (35 * math.pi ** 2)
values["energy of the test function in Y_n"] = {n: round(v, 6) for n, v in en.items()}
out["the energy for one interval is 1/3"] = abs(en[0] - 1 / 3) < 1e-6
out["energy is at least g(n-1) - 1/3"] = all(en[n] >= gain * (n - 1) - 1 / 3 for n in range(1, 9))
out["each further level adds at least g"] = all(en[n + 1] - en[n] >= gain for n in range(1, 8))
out["energy is at most 25(n+1)"] = all(en[n] <= 25 * (n + 1) for n in en)
out["false: each further level adds at least 1/2"] = all(en[n + 1] - en[n] >= 0.5 for n in range(1, 8))
ones = {n: energy(n, np.ones((2 ** n, 2 ** n))) for n in range(0, 7)}
out["false: without signs the energy grows"] = all(ones[n + 1] - ones[n] >= gain for n in range(1, 6))
g, C2 = gain, 36
out["constant 1/6: g(n-1) - 1/3 >= n/36 for n >= 37"] = all(g * (n - 1) - 1 / 3 >= n / C2 for n in range(37, 5000))


# 3. Transforms of scalar martingales in L^2 and L^4, and the constants of the extrapolation.
def bound_quotient(n, p, T, trials, eps_choices):
    best = 0.0
    for _ in range(trials):
        f = rng.standard_normal((2 ** n, T.shape[0]))
        for eps in eps_choices:
            t, m = transform(f, eps)
            a = np.mean(np.maximum(np.abs(t @ T.T).max(axis=1), 0) ** p) ** (1 / p)
            b = np.mean(np.maximum(np.abs((f - m) @ T.T).max(axis=1), 0) ** p) ** (1 / p)
            best = max(best, a / b)
    return best


out["scalar case: the constant of the transforms in L^2 is one"] = bound_quotient(4, 2.0, np.eye(1), 200, [(1, -1, 1, -1)]) <= 1 + 1e-9
out["false: the same in L^4"] = bound_quotient(4, 4.0, np.eye(1), 400, [(1, -1, 1, -1)]) <= 1 + 1e-9


def c_ext(p):
    return math.sqrt(5) * p / (p - 1) if p < 2 else 1.0 if p == 2 else 8 * p * math.sqrt(p / (p - 2))


def c_int(p):
    """The constant obtained by interpolation between 2 and 4."""
    return c_ext(4) ** (2 * (p - 2) / p)


grid = np.linspace(2, 4, 2001)[1:-1]
values["constants of the extrapolation near p = 2"] = {str(p): round(c_ext(p), 4) for p in (1.9, 1.999, 2, 2.001, 2.1)}
values["constants after interpolation"] = {str(p): round(c_int(p), 4) for p in (2.001, 2.01, 2.1, 3)}
out["interpolated constants are smaller for 2 < p < 4"] = all(c_int(p) < c_ext(p) for p in grid)
out["interpolated constants tend to one"] = abs(c_int(2 + 1e-6) - 1) < 1e-4
out["false: the constants of the extrapolation are bounded by 1000 for 2 < p < 4"] = all(
    c_ext(2 + 10.0 ** -k) <= 1000 for k in range(1, 9))
out["false: the constants of the extrapolation tend to one from below"] = abs(c_ext(2 - 1e-6) - 1) < 1e-1


# 4. The mean oscillation of the Hilbert transform, r = 2, A = 1, scalar step functions.
def maximal(x, a, f):
    """Uncentred maximal function of the step function with values f on the cells [a_i, a_{i+1})."""
    F = np.concatenate([[0], np.cumsum(f * np.diff(a))])
    P = np.unique(np.concatenate([a, [x]]))
    G = np.interp(P, a, F)
    i = np.searchsorted(P, x)
    best = 0.0
    for l in range(i + 1):
        for r in range(i, len(P)):
            if r > l:
                best = max(best, (G[r] - G[l]) / (P[r] - P[l]))
    return best


worst = 0.0
for _ in range(60):
    a = np.linspace(0, 1, 9)
    f = rng.standard_normal(8)
    left, L = rng.uniform(-0.5, 1), 2.0 ** rng.uniform(-4, 1)
    y = left + L * (np.arange(4000) + 0.5) / 4000
    lg = np.log(np.abs(y[:, None] - a[None, :]))
    h = ((lg[:, :-1] - lg[:, 1:]) @ f) / math.pi
    o = np.mean(np.abs(h - h.mean()))
    N = min(math.sqrt(maximal(x, a, f ** 2)) for x in left + L * np.linspace(0.02, 0.98, 25))
    if N > 0:
        worst = max(worst, o / N)
values["largest quotient oscillation / maximal function"] = round(worst, 4)
out["mean oscillation is at most (8A+6)N"] = worst <= 14
out["false: mean oscillation is at most N/100"] = worst <= 0.01

# 5. Arithmetic of the constants.
ns = np.arange(1, 10 ** 5)
out["39 sqrt(n+1) <= 56 sqrt n and n+1 <= 56 n"] = bool(np.all(39 * np.sqrt(ns + 1) <= 56 * np.sqrt(ns)))
out["false: 39 sqrt(n+1) <= 39 sqrt n"] = bool(np.all(39 * np.sqrt(ns + 1) <= 39 * np.sqrt(ns)))
out["39 sqrt(n+1) < n+1 exactly for n >= 1521"] = bool(np.all((1521 * (ns + 1) < (ns + 1) ** 2) == (ns >= 1521)))
out["5 sqrt(n+1) < n+1 exactly for n >= 25"] = bool(np.all((25 * (ns + 1) < (ns + 1) ** 2) == (ns >= 25)))
out["false: 39 sqrt(n+1) < n+1 exactly for n >= 1520"] = bool(np.all((1521 * (ns + 1) < (ns + 1) ** 2) == (ns >= 1520)))
delta = 2 / math.pi * math.log(27 / 16)
others = {"X": (math.sqrt(1 / 14), 1 / (4 * math.sqrt(2))), "Y": (math.sqrt(1 / 3), delta / math.sqrt(2))}
values["coefficients of the lower bounds of order sqrt n: Remark 1.2, first formalisation, here"] = {
    k: [round(a, 6), round(b, 6), round(1 / 6, 6)] for k, (a, b) in others.items()}
out["the lower coefficients 1/6 are smaller than the other two"] = all(1 / 6 < min(v) for v in others.values())
out["false: the lower coefficients 1/5 are smaller than the other two"] = all(1 / 5 < min(v) for v in others.values())
lam = 27 * np.sqrt(ns)
out["(n/36 - 10 n^2/lambda^2)/lambda >= sqrt(n)/1944"] = bool(
    np.all((ns / 36 - 10 * ns.astype(float) ** 2 / lam ** 2) / lam >= np.sqrt(ns) / 1944 - 1e-12))

bad = [k for k, v in out.items() if bool(v) == k.startswith("false:")]
Path(__file__).with_name("hilbert_umd_constants_all_exponents_and_filtrations_verification.json").write_text(
    json.dumps({"tests": {k: bool(v) for k, v in out.items()}, "values": values, "unexpected": bad}, indent=1) + "\n")
print(json.dumps(values, indent=1))
print("unexpected:", bad)
raise SystemExit(1 if bad else 0)
