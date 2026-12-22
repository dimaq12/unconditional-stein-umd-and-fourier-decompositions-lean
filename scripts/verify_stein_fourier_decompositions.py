#!/usr/bin/env python3
"""Numerical checks of the constants and inequalities of the paper.

The checks are illustrations, not proofs. The random seed is fixed; the output is written to
stein_fourier_decompositions_verification.json next to this script.
"""
import itertools
import json
import math
import os

import numpy as np

rng = np.random.default_rng(20240611)
out = {}
TOL = 1e-9


def vec_norm(v, kind):
    a = np.abs(v)
    return {"l1": a.sum(-1), "l2": np.sqrt((a ** 2).sum(-1)), "linf": a.max(-1)}[kind]


# --- 1. Levy, Kahane, Khintchine-Kahane on the full cube of signs
def kahane():
    worst_levy = worst_tail = worst_kk = 0.0
    for _ in range(120):
        n = int(rng.integers(1, 11))
        d = int(rng.integers(1, 7))
        x = rng.standard_normal((n, d)) * rng.exponential(size=(n, 1)) ** 2
        signs = np.array(list(itertools.product((-1, 1), repeat=n)))
        partial = np.cumsum(signs[:, :, None] * x[None], axis=1)
        for kind in ("l1", "l2", "linf"):
            norms = vec_norm(partial, kind)
            last, sup = norms[:, -1], norms.max(axis=1)
            grid = np.concatenate([[0.0], np.quantile(last, np.linspace(0, 1, 14))])
            tail = lambda t: float((last > t).mean())
            for t in grid:
                if tail(t) > 0:
                    worst_levy = max(worst_levy, float((sup > t).mean()) / (2 * tail(t)))
                for s in grid:
                    lhs = tail(t + s)
                    if lhs > 0:
                        worst_tail = max(worst_tail, lhs / (4 * tail(t) * tail(s)))
            for p, q in ((2, 1), (3, 1.5), (6, 0.5), (1, 0.3), (10, 2)):
                r = float((last ** p).mean() ** (1 / p) / (last ** q).mean() ** (1 / q))
                worst_kk = max(worst_kk, r / (8 ** (1 / q) * 3 * p))
    return {"levy_ratio_to_bound": worst_levy, "tail_ratio_to_bound": worst_tail,
            "moment_ratio_to_bound": worst_kk, "ok": max(worst_levy, worst_tail, worst_kk) <= 1 + TOL}


# --- 2. Burkholder's function and martingales
def burkholder():
    res = {}
    ok = True
    for p in (1.1, 1.5, 1.9, 2.0, 2.5, 4.0, 7.0):
        alpha = ((p - 1) / p) ** p * p ** 2 / (p - 1)
        psi = lambda u, v: (u + v) ** p - p * u * (u + v) ** (p - 1)
        u, v = rng.exponential(size=100000), rng.exponential(size=100000)
        gap = alpha * psi(u, v) - (v ** p - (p - 1) ** p * u ** p)
        gap /= (u + v) ** p
        point = float(gap.min() if p >= 2 else (-gap).min())
        # tangent inequality along lines
        A, C1, C2 = 100000, None, None
        x, y, h, k = (rng.standard_normal((A, 3)) for _ in range(4))
        k *= (rng.uniform(0, 1, A) * np.linalg.norm(h, axis=1) / np.linalg.norm(k, axis=1))[:, None]
        if p < 2:
            h, k = k, h
        n = lambda z: np.sqrt((z ** 2).sum(1) + 0.01)
        nx, ny, w = n(x), n(y), n(x) + n(y)
        lin = -p * (p - 1) * w ** (p - 2) * (x * h).sum(1) + \
            p * w ** (p - 2) * (1 - (p - 2) * nx / ny) * (y * k).sum(1)
        t = psi(nx, ny) + lin - psi(n(x + h), n(y + k))
        t /= (w + n(h) + n(k)) ** p
        tangent = float(t.min() if p >= 2 else (-t).min())
        # martingales on a regular tree with unequal weights, values in R^2
        best = 0.0
        for _ in range(60):
            f, g, prob = np.zeros((1, 2)), np.zeros((1, 2)), np.ones(1)
            for _ in range(7):
                a = rng.exponential(size=f.shape[0]) * 2
                b = rng.exponential(size=f.shape[0]) * 2
                e = rng.standard_normal(f.shape) * np.linalg.norm(f + 0.3, axis=1)[:, None]
                q = b / (a + b)
                up, dn = a[:, None] * e, -b[:, None] * e
                s = rng.choice([-1, 1])
                f, g, prob = (np.concatenate([f + up, f + dn]), np.concatenate([g + s * up, g + s * dn]),
                              np.concatenate([prob * q, prob * (1 - q)]))
            num = (prob * np.linalg.norm(g, axis=1) ** p).sum() ** (1 / p)
            den = (prob * np.linalg.norm(f, axis=1) ** p).sum() ** (1 / p)
            best = max(best, float(num / den))
        const = max(p - 1, 1 / (p - 1))
        good = point >= -1e-9 and tangent >= -1e-9 and best <= const + TOL
        ok = ok and good
        res[str(p)] = {"majorant_min_gap": point, "tangent_min_gap": tangent,
                       "largest_ratio": best, "constant": const}
    return {"exponents": res, "ok": ok}


# --- 3. Stein's inequality in l^2, finite binary filtrations, equal and unequal weights of the atoms
def stein():
    worst = {"equal_weights": 0.0, "unequal_weights": 0.0}
    m = 5
    signs = np.array(list(itertools.product((-1, 1), repeat=m)))
    for p in (1.2, 1.5, 3.0, 5.0):
        const = max(p - 1, 1 / (p - 1))
        for trial in range(300):
            name = "equal_weights" if trial % 2 else "unequal_weights"
            w = np.ones(2 ** m) if trial % 2 else rng.exponential(size=2 ** m) ** 3 + 1e-6
            w = w / w.sum()
            f = rng.standard_normal((m, 2 ** m, 2)) * rng.exponential(size=(m, 2 ** m, 1)) ** 3
            e = np.empty_like(f)
            ks = rng.integers(0, m + 1, m)
            for j, k in enumerate(ks):
                ww = w.reshape(2 ** k, -1, 1)
                b = (f[j].reshape(2 ** k, -1, 2) * ww).sum(axis=1, keepdims=True) / ww.sum(axis=1, keepdims=True)
                e[j] = np.broadcast_to(b, (2 ** k, 2 ** (m - k), 2)).reshape(2 ** m, 2)
            norm = lambda a: (np.linalg.norm(np.einsum("sj,jxd->sxd", signs, a), axis=2) ** p @ w).mean() ** (1 / p)
            worst[name] = max(worst[name], float(norm(e) / norm(f)) / const)
    return {"largest_ratio_to_constant": worst, "ok": max(worst.values()) <= 1 + TOL}


# --- 4. Reciprocal Poisson windows
def windows():
    best = (0.0, 0)
    for n in range(2, 5001):
        r = math.isqrt(n)
        logs = [k * math.log(n) - math.lgamma(k + 1) - n for k in range(n - 2 * r, n - r)]
        best = max(best, (2.0 / math.fsum(math.exp(v) for v in logs), n))
    # direct evaluation from the definition for small n
    direct = 0.0
    for n in range(2, 60):
        seq = [0.0]
        for m in range(0, n + 1):
            if n - math.sqrt(n) <= m:
                b = math.fsum(n ** k / math.factorial(k) for k in range(0, m) if m - math.sqrt(n) <= k)
                seq.append(math.exp(n) / b)
        seq.append(0.0)
        direct = max(direct, sum(abs(a - b) for a, b in zip(seq, seq[1:])))
    # e^n / (28 sqrt n) <= n^(n-k) / (n-k)! <= e^n / sqrt(8 pi n / 5) for 0 <= k <= 2 sqrt n
    stirling = True
    for n in range(2, 2001):
        for k in range(0, min(n, math.isqrt(4 * n)) + 1):
            v = math.exp((n - k) * math.log(n) - math.lgamma(n - k + 1) - n) * math.sqrt(n)
            stirling = stirling and 1 / 28 <= v * (1 + 1e-12) and v <= math.sqrt(5 / (8 * math.pi)) * (1 + 1e-12)
    exact = 2 * math.exp(4) / 5
    gauss = 0.5 * (math.erf(2 / math.sqrt(2)) - math.erf(1 / math.sqrt(2)))
    n = 10 ** 6
    r = math.isqrt(n)
    far = 2 / math.fsum(math.exp(k * math.log(n) - math.lgamma(k + 1) - n) for k in range(n - 2 * r, n - r))
    return {"largest_variation": best[0], "attained_at": best[1], "two_exp4_over_5": exact,
            "largest_variation_direct_n_below_60": direct, "variation_at_n_10^6": far,
            "gaussian_limit": 2 / gauss, "term_bounds_n_up_to_2000": stirling,
            "ok": stirling and abs(best[0] - exact) < 1e-9 and best[1] == 4 and abs(direct - exact) < 1e-9}


# --- 5. Endpoint decomposition on the circle
def half_lines(p):
    """Lower quotients for the partition {n < 0}, {n >= 0}; 1 / sin(pi / p) is a lower bound for the constant.

    Extremal family: f = h - cos(pi / p) conj(h), h = ((1 + z) / (1 - z)) ** a, z = r exp(2 pi i t), a near 1 / p.
    Second family: Poisson kernels.
    """
    pc = p / (p - 1)
    grid = 2 ** 18
    circle = np.exp(2j * math.pi * (np.arange(grid) + 0.5) / grid)
    norm = lambda a, s: float((np.abs(a) ** s).mean() ** (1 / s))
    quot = lambda f, g: (norm(f, p) ** pc + norm(g, p) ** pc) ** (1 / pc) / norm(f + g, p)
    proj, both, poisson = 0.0, 0.0, 0.0
    for k in (8, 11, 14):
        z = (1 - 2.0 ** -k) * circle
        poisson = max(poisson, quot(1 / (1 - z), np.conj(z / (1 - z))))
        for s in (0.8, 0.9, 1.0, 1.1, 1.2):
            h = ((1 + z) / (1 - z)) ** (s / p)
            plus, minus = h - math.cos(math.pi / p), -math.cos(math.pi / p) * (np.conj(h) - 1)
            proj = max(proj, norm(plus, p) / norm(plus + minus, p))
            both = max(both, quot(plus, minus))
    return {"one_over_sin_pi_over_p": 1 / math.sin(math.pi / p), "projection_ratio": proj,
            "extremal_family_ratio": both, "poisson_kernel_ratio": poisson}


def endpoint():
    res = {}
    ok = True
    for p in (1.25, 4 / 3, 1.5, 1.75):
        pc = p / (p - 1)
        c = p * (128 / (p - 1) + 4)
        const = c ** (1 / p) * ((3 - p) / (2 - p)) ** (1 / pc)
        low = up = 0.0
        for size in (8, 32, 128, 512):
            grid = 8 * size
            for trial in range(24):
                if trial == 0:
                    coef = np.ones(size, complex)
                elif trial == 1:
                    coef = np.exp(1j * math.pi * np.arange(size) ** 2 / size)
                else:
                    coef = (rng.standard_normal(size) + 1j * rng.standard_normal(size)) * \
                        (1 + np.arange(size)) ** (-rng.uniform(0, 1.2))
                kind = trial % 4
                if kind == 0:
                    cuts = np.arange(1, size)
                elif kind == 1:
                    cuts = np.unique(2 ** np.arange(0, int(math.log2(size))))
                elif kind == 2:
                    cuts = np.unique(rng.integers(1, size, size // 4))
                else:
                    cuts = np.unique(rng.integers(1, size, 4))
                full = np.fft.ifft(coef, grid) * grid
                lab = np.zeros(size, int)
                lab[cuts] = 1
                lab = np.cumsum(lab)
                parts = np.zeros((lab[-1] + 1, size), complex)
                parts[lab, np.arange(size)] = coef
                vals = np.abs(np.fft.ifft(parts, grid, axis=1) * grid)
                norm = lambda a, s: (a ** s).mean(-1) ** (1 / s)
                low = max(low, float((norm(vals, p) ** pc).sum() ** (1 / pc) / norm(np.abs(full), p)))
                up = max(up, float(norm(np.abs(full), pc) / (norm(vals, pc) ** p).sum() ** (1 / p)))
        two = half_lines(p)
        top = max(low, two["extremal_family_ratio"], two["poisson_kernel_ratio"])
        # the norm of the Riesz projection is 1 / sin(pi / p); its quotients cannot exceed it
        ok = ok and top <= const and up <= const and two["projection_ratio"] <= two["one_over_sin_pi_over_p"] + 1e-6
        res["%.4f" % p] = {"largest_lower_ratio_random": low, "largest_upper_ratio_random": up,
                           "half_lines": two, "largest_lower_ratio": top, "constant": const}
    # the exponent p' cannot be lowered: Dirichlet kernels and singletons
    growth = []
    p, q = 1.5, 2.5
    for size in (16, 64, 256, 1024):
        v = np.abs(np.fft.fft(np.ones(size), 16 * size))
        growth.append(float(size ** (1 / q) / (v ** p).mean() ** (1 / p)))
    return {"exponents": res, "dirichlet_kernel_ratios_p_1.5_q_2.5": growth,
            "ok": ok and all(a < b for a, b in zip(growth, growth[1:]))}


# --- 6. Weak type of the partial sums
def weak_ratio(values, l1):
    """sup over s of s |{|D_I g| >= s}| / ||g||_1, for the values of D_I g on an equidistant grid."""
    v = np.sort(np.abs(values))[::-1]
    return float((v * np.arange(1, v.size + 1)).max() / v.size / l1)


def comb_ratio(c, width, grid=2 ** 13):
    """The same quotient for the measure (1/m) sum_j c_j delta_{j/m} and I = {0, ..., width - 1}.

    A measure is a limit of narrow pulses with the same total mass, so the constant for L^1 applies to it.
    """
    m = len(c)
    pulses = np.zeros(grid, complex)
    pulses[::grid // m] = c
    co = np.fft.fft(pulses) / m
    co[width:] = 0
    return weak_ratio(np.fft.ifft(co) * grid, np.abs(c).mean())


def weak_type():
    """Quotients in the weak type (1,1) estimate, to be compared with the proved constant 64.

    The quotient 1 is attained for a trivial reason: D_I g = g for g = e_n with n in I. An alternating comb of m
    pulses, m even, has the coefficients 1 at m/2 + mZ and 0 elsewhere; for width m its projection is therefore a
    single exponential again. The combs with a change of sign in the middle are not of this kind.
    """
    steps = 0.0
    grid = 4096
    for _ in range(200):
        g = np.zeros(grid, complex)
        for _ in range(int(rng.integers(1, 5))):
            pos, w = int(rng.integers(0, grid)), int(rng.integers(1, 200))
            g[pos:pos + w] += rng.standard_normal() + 1j * rng.standard_normal()
        co = np.fft.fft(g) / grid
        a = int(rng.integers(0, 200))
        b = a + int(rng.integers(1, 400))
        mask = np.zeros(grid)
        mask[a:b] = 1
        steps = max(steps, weak_ratio(np.fft.ifft(co * mask) * grid, np.abs(g).mean()))
    character = weak_ratio(np.exp(2j * math.pi * 3 * np.arange(grid) / grid), 1.0)
    pulse = {str(w): comb_ratio(np.ones(1), w) for w in (2, 8, 64)}
    alternating, flipped = {}, {}
    for m in (8, 16, 32, 64):
        c = (-1.0) ** np.arange(m)
        alternating[str(m)] = comb_ratio(c, m)
        flipped[str(m)] = max(comb_ratio(np.where(np.arange(m) < m // 2, c, -c), w) for w in range(1, m + 1))
    largest = max(steps, character, *pulse.values(), *alternating.values(), *flipped.values())
    return {"proved_constant": 64, "largest_ratio": largest, "single_exponential": character,
            "random_step_functions": steps, "single_pulse_by_width": pulse, "alternating_comb_by_size": alternating,
            "comb_with_sign_change_by_size": flipped, "ok": largest <= 64}


# --- 7. Passage between the circle and the line
def transference():
    p, a, b = 3.0, -0.6, 0.7
    g = lambda t: np.where(np.abs(t) < 1, np.exp(-1 / np.maximum(1 - t ** 2, 1e-12)), 0) * (1 + 0.5j * t)
    nodes, wts = np.polynomial.legendre.leggauss(400)
    xi = (b - a) / 2 * nodes + (a + b) / 2
    x = np.linspace(-60, 60, 48001)
    F = np.zeros(x.size, complex)
    for z, w in zip(xi, wts * (b - a) / 2):
        F += w * g(np.array(z)) * np.exp(2j * math.pi * x * z)
    line = float((np.abs(F) ** p).sum() * (x[1] - x[0]))
    vals = {}
    for M in (8, 32, 128, 512):
        n = np.arange(math.ceil(M * a), math.ceil(M * b))
        grid = 64 * M
        t = np.fft.ifft(np.bincount(n - n[0], weights=g(n / M).real, minlength=grid)[:grid] +
                        1j * np.bincount(n - n[0], weights=g(n / M).imag, minlength=grid)[:grid]) * grid / M
        vals[str(M)] = float(M * (np.abs(t) ** p).mean())
    # the tail of the line integral beyond |x| = 60 is of order 60 ** (-2)
    last = vals["512"]
    return {"line_truncated_at_60": line, "circle_scaled": vals, "ok": abs(last - line) / line < 0.01}


# --- 8. Partitions of the integers with two half-lines and one-point intervals
def partitions():
    """On the frequencies of f a partition of Z acts as the finite family of the hulls of the traces."""
    p, grid, res, same = 1.5, 4096, 0.0, True
    pc = p / (p - 1)
    const = (p * (128 / (p - 1) + 4)) ** (1 / p) * ((3 - p) / (2 - p)) ** (1 / pc)
    norm = lambda a, s: float((np.abs(a) ** s).mean() ** (1 / s))
    up = 0.0
    for _ in range(60):
        freq = np.sort(rng.choice(np.arange(-300, 300), int(rng.integers(2, 80)), replace=False))
        coef = rng.standard_normal(freq.size) + 1j * rng.standard_normal(freq.size)
        cuts = np.unique(rng.integers(-350, 350, int(rng.integers(1, 40))))
        lab = np.searchsorted(cuts, freq, side="right")  # label 0 and label cuts.size: half-lines
        poly = lambda sel: np.fft.ifft(np.bincount(freq[sel] % grid, coef[sel].real, grid) +
                                       1j * np.bincount(freq[sel] % grid, coef[sel].imag, grid)) * grid
        f = poly(np.ones(freq.size, bool))
        parts = []
        for k in np.unique(lab):
            hull = (freq >= freq[lab == k].min()) & (freq < freq[lab == k].max() + 1)
            same = same and bool(np.array_equal(hull, lab == k))
            parts.append(poly(hull))
        res = max(res, sum(norm(g, p) ** pc for g in parts) ** (1 / pc) / norm(f, p))
        up = max(up, norm(f, pc) / sum(norm(g, pc) ** p for g in parts) ** (1 / p))
    # upper l^s(L^r)-decompositions, r > 2, require s <= r': Dirichlet kernels and one-point intervals
    r, growth, at_dual = 3.0, [], []
    for size in (16, 64, 256, 1024):
        d = norm(np.fft.fft(np.ones(size), 16 * size), r)
        growth.append(d / size ** (1 / r))
        at_dual.append(d / size ** (1 - 1 / r))
    ok = same and res <= const and up <= const and growth[-1] > 2 * growth[0] and max(at_dual) < 2 * min(at_dual)
    return {"constant": const, "largest_lower_ratio": res, "largest_upper_ratio": up, "hulls_agree": same,
            "upper_ratio_exponent_r": growth, "upper_ratio_exponent_r_dual": at_dual, "ok": ok}


for name, fun in (("levy_kahane_khintchine", kahane), ("burkholder", burkholder), ("stein_dyadic_hilbert", stein),
                  ("poisson_windows", windows), ("endpoint_decompositions", endpoint),
                  ("weak_type", weak_type), ("circle_line", transference), ("partitions", partitions)):
    out[name] = fun()
    print(name, out[name]["ok"], flush=True)


def clean(o):
    if isinstance(o, dict):
        return {k: clean(v) for k, v in o.items()}
    if isinstance(o, list):
        return [clean(v) for v in o]
    if isinstance(o, (bool, np.bool_)):
        return bool(o)
    if isinstance(o, (float, np.floating)):
        return float("%.10g" % o)
    return o


out["all_ok"] = all(v["ok"] for v in out.values())
path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "stein_fourier_decompositions_verification.json")
with open(path, "w") as fh:
    json.dump(clean(out), fh, indent=2, sort_keys=True)
    fh.write("\n")
print("all_ok", out["all_ok"])
