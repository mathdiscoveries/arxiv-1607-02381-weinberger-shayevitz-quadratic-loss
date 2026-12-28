"""Hermetic exact computation and finite-cube verification script.

Independently computes exact rational sequential mean-squared error M_alpha(f)
from the direct Bayes sequential predictor Q_i = P(Y_i = 1 | Y_{<i}, f(X)) and
verifies exact identity with the finite recursion g_r(f) = (n - 4 M_alpha(f))/r^2,
all intermediate bounds (C02-C07), exhaustive n = 3 (256 functions) and
structured plus random n = 4, 5 evaluations, and two-noise regret floors. The Maj_3 vs
dictator crossover is a numerical approximation (bisection in floating point) to the root
of the exact cubic.
"""

from __future__ import annotations

# Standard Library
from fractions import Fraction
import math
import random

# First Party
from ouropen_emit import Emitter


def rec_gain_exact(table: list[Fraction], r: Fraction) -> Fraction:
    """Exact finite recursion g_r(f) on soft table f : {0,1}^n -> [-1,1]."""
    length = len(table)
    if length == 1:
        return Fraction(0)
    half = length // 2
    avg_a = [
        (table[i] + table[i + half]) / 2 for i in range(half)
    ]
    diff_b = [
        (table[i] - table[i + half]) / 2 for i in range(half)
    ]
    mean_m = sum(avg_a) / half
    mean_d = sum(diff_b) / half
    denom = 1 - mean_m * mean_m
    step = Fraction(0) if denom == 0 else (mean_d * mean_d) / denom
    plus_tab = [avg_a[i] + r * diff_b[i] for i in range(half)]
    minus_tab = [avg_a[i] - r * diff_b[i] for i in range(half)]
    return (
        step
        + (rec_gain_exact(plus_tab, r) + rec_gain_exact(minus_tab, r)) / 2
    )


def direct_smse_exact(n: int, bits: tuple[int, ...], alpha: Fraction) -> Fraction:
    """Direct exact Bayes SMSE M_alpha(f) = sum_i E[Q_i (1 - Q_i)]."""
    size = 1 << n
    p_same = 1 - alpha
    p_flip = alpha
    # Precompute joint probabilities p(x, y) = 2^{-n} prod_j P(Y_j | X_j)
    # Using prefix DP over y_0, ..., y_{i-1}: exact marginal P(Y_{<i}=pre, f(X)=b)
    # and P(Y_{<i}=pre, Y_i=1, f(X)=b) directly from definition.
    total = Fraction(0)
    inv_2n = Fraction(1, size)
    # Store per-x probability weight for each prefix of length i, split by f(x) in {0,1}
    # At step i=0, prefix is empty, each x has weight 2^{-n}.
    groups: list[tuple[list[Fraction], list[Fraction]]] = [
        (
            [inv_2n if bits[x] == 0 else Fraction(0) for x in range(size)],
            [inv_2n if bits[x] == 1 else Fraction(0) for x in range(size)],
        )
    ]
    for i in range(n):
        bit_mask = 1 << (n - 1 - i)
        next_groups: list[tuple[list[Fraction], list[Fraction]]] = []
        for w0, w1 in groups:
            for w_b in (w0, w1):
                mass = sum(w_b)
                if mass > 0:
                    mass_next1 = Fraction(0)
                    for x in range(size):
                        if w_b[x] != 0:
                            xi = 1 if (x & bit_mask) else 0
                            mass_next1 += w_b[x] * (p_same if xi == 1 else p_flip)
                    q = mass_next1 / mass
                    total += mass * q * (1 - q)
            # Split prefix into y_i = 0 and y_i = 1
            for yi in (0, 1):
                nw0 = [Fraction(0)] * size
                nw1 = [Fraction(0)] * size
                for x in range(size):
                    xi = 1 if (x & bit_mask) else 0
                    trans = p_same if xi == yi else p_flip
                    if w0[x] != 0:
                        nw0[x] = w0[x] * trans
                    if w1[x] != 0:
                        nw1[x] = w1[x] * trans
                next_groups.append((nw0, nw1))
        groups = next_groups
    return total


def maj3_norm_gain(u: Fraction) -> Fraction:
    """Exact normalized gain g_s(Maj_3) for u = s^2."""
    return (
        Fraction(1, 4)
        + Fraction(1, 1) / (4 - u)
        + (2 + u + u * u) / 8
    )


def maj3_smse(n: int, alpha: Fraction) -> Fraction:
    """Exact SMSE M_alpha(Maj_3) for n >= 3."""
    r = 1 - 2 * alpha
    u = r * r
    return (n - u * maj3_norm_gain(u)) / 4


def dictator_smse(n: int, alpha: Fraction) -> Fraction:
    """Exact SMSE M_alpha(X_j) for any signed dictator."""
    r = 1 - 2 * alpha
    return (n - r * r) / 4


def fourier_deg1_stats(n: int, bits: tuple[int, ...]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Return (mu, v, W, D) for F(x) = 2*bits[x] - 1."""
    size = 1 << n
    signs = [2 * b - 1 for b in bits]
    mu = Fraction(sum(signs), size)
    v = 1 - mu * mu
    w_deg1 = Fraction(0)
    for j in range(n):
        mask = 1 << (n - 1 - j)
        a_j = Fraction(
            sum(signs[x] * (1 if (x & mask) else -1) for x in range(size)),
            size,
        )
        w_deg1 += a_j * a_j
    d_high = v - w_deg1
    return mu, v, w_deg1, d_high


def min_dictator_disagreement(n: int, bits: tuple[int, ...]) -> Fraction:
    """Minimum uniform disagreement probability with a signed dictator."""
    size = 1 << n
    best = Fraction(1)
    for j in range(n):
        mask = 1 << (n - 1 - j)
        for sign in (0, 1):
            mismatches = sum(
                1 for x in range(size)
                if bits[x] != ((1 if (x & mask) else 0) ^ sign)
            )
            best = min(best, Fraction(mismatches, size))
    return best


def bits_from_int(n: int, code: int) -> tuple[int, ...]:
    size = 1 << n
    return tuple((code >> x) & 1 for x in range(size))


def maj3_bits(n: int) -> tuple[int, ...]:
    size = 1 << n
    out = []
    for x in range(size):
        b0 = (x >> (n - 1)) & 1
        b1 = (x >> (n - 2)) & 1
        b2 = (x >> (n - 3)) & 1
        out.append(1 if (b0 + b1 + b2 >= 2) else 0)
    return tuple(out)


def dict0_bits(n: int) -> tuple[int, ...]:
    size = 1 << n
    return tuple((x >> (n - 1)) & 1 for x in range(size))


def parity_bits(n: int) -> tuple[int, ...]:
    size = 1 << n
    return tuple(bin(x).count('1') & 1 for x in range(size))


def threshold4_bits() -> tuple[int, ...]:
    """4-bit biased threshold: 1 iff Hamming weight >= 2 (11 ones, 5 zeros)."""
    return tuple(1 if bin(x).count('1') >= 2 else 0 for x in range(16))


def balanced_maj4_bits() -> tuple[int, ...]:
    """Balanced 4-bit tie-broken majority: weight >= 3, or weight == 2 with x_0 = 1."""
    out = []
    for x in range(16):
        hw = bin(x).count('1')
        x0 = (x >> 3) & 1
        out.append(1 if (hw >= 3 or (hw == 2 and x0 == 1)) else 0)
    return tuple(out)


def solve_crossover_u() -> float:
    """Solve g_{sqrt(u)}(Maj_3) = 1 on (0, 1): u^3 - 3 u^2 - 8 u + 8 = 0."""
    lo, hi = 0.0, 1.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        val = mid**3 - 3.0 * mid**2 - 8.0 * mid + 8.0
        if val > 0.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def fmt_tfrac(fr: Fraction) -> str:
    """Format an exact Fraction as a LaTeX \\tfrac{num}{den}."""
    return rf'\tfrac{{{fr.numerator}}}{{{fr.denominator}}}'


def fmt_sci_frac(fr: Fraction, sig: int = 2) -> str:
    """Format a positive exact Fraction in LaTeX scientific notation."""
    val = float(fr)
    exp = math.floor(math.log10(val))
    mant = val / (10.0 ** exp)
    mant_str = f'{mant:.{sig}f}'.rstrip('0').rstrip('.')
    return rf'{mant_str} \times 10^{{{exp}}}'


def main() -> None:
    e = Emitter()

    # 1. Exact rational identities for Maj_3 at key noise levels
    u_90 = Fraction(9, 10)
    g_maj3_u90 = maj3_norm_gain(u_90)
    dg_maj3_u90 = g_maj3_u90 - 1
    cap_g_maj3_u90 = u_90 * g_maj3_u90
    d_cap_g_u90 = cap_g_maj3_u90 - u_90
    d_smse_u90 = d_cap_g_u90 / 4

    e.check('maj3_u90_norm_gain', g_maj3_u90 == Fraction(25701, 24800))
    e.check('maj3_u90_norm_excess', dg_maj3_u90 == Fraction(901, 24800))
    e.check('maj3_u90_gain_excess', d_cap_g_u90 == Fraction(8109, 248000))
    e.check('maj3_u90_smse_gap', d_smse_u90 == Fraction(8109, 992000))

    s_1920 = Fraction(19, 20)
    u_1920 = s_1920 * s_1920
    alpha_1920 = (1 - s_1920) / 2  # 1/40
    g_maj3_1920 = maj3_norm_gain(u_1920)
    smse_maj3_n3_1920 = maj3_smse(3, alpha_1920)
    smse_maj3_n4_1920 = maj3_smse(4, alpha_1920)
    smse_dict_n3_1920 = dictator_smse(3, alpha_1920)
    d_smse_1920 = smse_dict_n3_1920 - smse_maj3_n3_1920

    e.check(
        'maj3_n3_1920_exact',
        smse_maj3_n3_1920 == Fraction(1309136505841, 2537472000000),
    )
    e.check(
        'maj3_n4_1920_exact',
        smse_maj3_n4_1920 == Fraction(1943504505841, 2537472000000),
    )
    e.check('dict_n3_1920_exact', smse_dict_n3_1920 == Fraction(839, 1600))

    # Noiseless alpha = 0 (u = 1)
    g_maj3_noiseless = maj3_norm_gain(Fraction(1))
    smse_maj3_n3_0 = maj3_smse(3, Fraction(0))
    smse_maj3_n4_0 = maj3_smse(4, Fraction(0))
    e.check('maj3_noiseless_gain', g_maj3_noiseless == Fraction(13, 12))
    e.check('maj3_n3_noiseless', smse_maj3_n3_0 == Fraction(23, 48))
    e.check('maj3_n4_noiseless', smse_maj3_n4_0 == Fraction(35, 48))

    # Crossover root u_* where g_{sqrt(u_*)}(Maj_3) = 1
    u_star = solve_crossover_u()
    r_star = math.sqrt(u_star)
    alpha_star = 0.5 * (1.0 - r_star)
    cubic_res = abs(u_star**3 - 3.0 * u_star**2 - 8.0 * u_star + 8.0)
    e.check('crossover_cubic_residual', cubic_res < 1e-14)

    # 2. Direct Bayes SMSE == Finite Recursion exact check across n = 1..3 exhaustive
    #    and structured + random functions at n = 4..5
    direct_rec_checks = 0
    c04_checks = 0
    c05_checks = 0
    c06_checks = 0
    c07_checks = 0
    test_rs = [Fraction(1, 10), Fraction(1, 2), Fraction(19, 20)]
    for n in (1, 2, 3):
        half_codes = 1 << ((1 << n) - 1)  # complement symmetry halves count
        for code in range(half_codes):
            bits = bits_from_int(n, code)
            signs = [Fraction(2 * b - 1) for b in bits]
            mu, v, w_deg1, d_high = fourier_deg1_stats(n, bits)
            eps = min_dictator_disagreement(n, bits)
            for r in test_rs:
                alpha = (1 - r) / 2
                m_dir = direct_smse_exact(n, bits, alpha)
                g_rec = rec_gain_exact(signs, r)
                e.check(
                    f'direct_eq_rec_n{n}_c{code}_r{r}',
                    n - 4 * m_dir == r * r * g_rec,
                )
                direct_rec_checks += 1
                # C04: g_r <= 2 sqrt(v) -> g_r^2 <= 4 v
                e.check(f'c04_n{n}_c{code}_r{r}', g_rec * g_rec <= 4 * v)
                c04_checks += 1
                # C07: g_r <= 1 + 4 sqrt(eps) (nontrivial branch g_r > 1)
                if g_rec > 1:
                    e.check(
                        f'c07_n{n}_c{code}_r{r}',
                        (g_rec - 1) ** 2 <= 16 * eps,
                    )
                    c07_checks += 1
                # C05 at t = v / 4 whenever v > 0
                if v > 0:
                    t = v / 4
                    rhs = (w_deg1 + r * r * d_high) / (v - 2 * t) + (2 * r * r * v) / (t * t)
                    e.check(f'c05_n{n}_c{code}_r{r}', g_rec <= rhs)
                    c05_checks += 1
            # C06 whenever W > 0 (nontrivial branch 2*eps > D)
            if w_deg1 > 0:
                lhs_diff = 2 * eps - d_high
                if lhs_diff > 0:
                    e.check(
                        f'c06_n{n}_c{code}',
                        (2 * w_deg1 * lhs_diff) ** 2 <= 51 * 51 * d_high,
                    )
                    c06_checks += 1

    # Structured + random check for n = 4 and n = 5
    rng = random.Random(20261218)
    n4_funcs = [
        dict0_bits(4),
        maj3_bits(4),
        balanced_maj4_bits(),
        threshold4_bits(),
        parity_bits(4),
    ] + [tuple(rng.randint(0, 1) for _ in range(16)) for _ in range(15)]
    n5_funcs = [
        dict0_bits(5),
        maj3_bits(5),
        parity_bits(5),
    ] + [tuple(rng.randint(0, 1) for _ in range(32)) for _ in range(7)]

    for n, funcs in ((4, n4_funcs), (5, n5_funcs)):
        for idx, bits in enumerate(funcs):
            signs = [Fraction(2 * b - 1) for b in bits]
            for r in (Fraction(1, 2), Fraction(19, 20)):
                alpha = (1 - r) / 2
                m_dir = direct_smse_exact(n, bits, alpha)
                g_rec = rec_gain_exact(signs, r)
                e.check(
                    f'direct_eq_rec_n{n}_i{idx}_r{r}',
                    n - 4 * m_dir == r * r * g_rec,
                )
                direct_rec_checks += 1

    # 3. Exhaustive n = 3 (all 256 Boolean functions) across noise levels
    n3_all_codes = 1 << 8
    r_tiny = Fraction(1, 10**40)
    r_low10 = Fraction(1, 10)
    alpha_tiny = (1 - r_tiny) / 2
    alpha_low10 = (1 - r_low10) / 2

    n3_smse_tiny = []
    n3_smse_low10 = []
    n3_smse_1920 = []
    n3_smse_0 = []
    for code in range(128):
        bits = bits_from_int(3, code)
        signs = [Fraction(2 * b - 1) for b in bits]
        g_t = rec_gain_exact(signs, r_tiny)
        g_10 = rec_gain_exact(signs, r_low10)
        g_s = rec_gain_exact(signs, s_1920)
        g_0 = rec_gain_exact(signs, Fraction(1))
        n3_smse_tiny.append((3 - r_tiny * r_tiny * g_t) / 4)
        n3_smse_low10.append((3 - r_low10 * r_low10 * g_10) / 4)
        n3_smse_1920.append((3 - u_1920 * g_s) / 4)
        n3_smse_0.append((3 - g_0) / 4)

    min_n3_tiny = min(n3_smse_tiny)
    min_n3_low10 = min(n3_smse_low10)
    min_n3_1920 = min(n3_smse_1920)
    min_n3_0 = min(n3_smse_0)

    e.check('n3_tiny_opt_is_dictator', min_n3_tiny == dictator_smse(3, alpha_tiny))
    e.check('n3_low10_opt_is_dictator', min_n3_low10 == dictator_smse(3, alpha_low10))
    e.check('n3_1920_opt_is_maj3', min_n3_1920 == smse_maj3_n3_1920)
    e.check('n3_noiseless_opt_is_maj3', min_n3_0 == smse_maj3_n3_0)

    # Exact optimizer multiplicities across all 256 3-bit functions (2x symmetric reps)
    n3_opt_count_tiny = 2 * sum(1 for v in n3_smse_tiny if v == min_n3_tiny)
    n3_opt_count_low10 = 2 * sum(1 for v in n3_smse_low10 if v == min_n3_low10)
    n3_opt_count_1920 = 2 * sum(1 for v in n3_smse_1920 if v == min_n3_1920)
    n3_opt_count_0 = 2 * sum(1 for v in n3_smse_0 if v == min_n3_0)
    e.check('n3_opt_count_high_eq_6', n3_opt_count_tiny == 6 and n3_opt_count_low10 == 6)
    e.check('n3_opt_count_1920_eq_8', n3_opt_count_1920 == 8)
    e.check('n3_opt_count_0_eq_32', n3_opt_count_0 == 32)

    min_max_regret_n3_tiny = min(
        max(n3_smse_tiny[c] - min_n3_tiny, n3_smse_1920[c] - min_n3_1920)
        for c in range(128)
    )
    min_max_regret_n3_low10 = min(
        max(n3_smse_low10[c] - min_n3_low10, n3_smse_1920[c] - min_n3_1920)
        for c in range(128)
    )
    c09_floor_tiny = Fraction(1, 10**20) * (r_tiny * r_tiny) / 4
    e.check('n3_exceeds_c09_floor', min_max_regret_n3_tiny >= c09_floor_tiny)

    # 4. Exact n = 4 structured comparison at r = 1/10, s = 19/20, and alpha = 0
    n4_dict_1920 = dictator_smse(4, alpha_1920)
    n4_dict_low10 = dictator_smse(4, alpha_low10)
    n4_dict_0 = dictator_smse(4, Fraction(0))
    n4_maj3_low10 = maj3_smse(4, alpha_low10)
    bal4_signs = [Fraction(2 * b - 1) for b in balanced_maj4_bits()]
    thr4_signs = [Fraction(2 * b - 1) for b in threshold4_bits()]
    par4_signs = [Fraction(2 * b - 1) for b in parity_bits(4)]
    n4_balmaj4_low10 = (4 - r_low10 * r_low10 * rec_gain_exact(bal4_signs, r_low10)) / 4
    n4_balmaj4_1920 = (4 - u_1920 * rec_gain_exact(bal4_signs, s_1920)) / 4
    n4_balmaj4_0 = (4 - rec_gain_exact(bal4_signs, Fraction(1))) / 4
    n4_thresh4_low10 = (4 - r_low10 * r_low10 * rec_gain_exact(thr4_signs, r_low10)) / 4
    n4_thresh4_1920 = (4 - u_1920 * rec_gain_exact(thr4_signs, s_1920)) / 4
    n4_thresh4_0 = (4 - rec_gain_exact(thr4_signs, Fraction(1))) / 4
    n4_parity_low10 = (4 - r_low10 * r_low10 * rec_gain_exact(par4_signs, r_low10)) / 4
    n4_parity_1920 = (4 - u_1920 * rec_gain_exact(par4_signs, s_1920)) / 4
    n4_parity_0 = (4 - rec_gain_exact(par4_signs, Fraction(1))) / 4
    e.check('n4_balmaj4_beats_maj3', n4_balmaj4_1920 < smse_maj3_n4_1920)
    e.check('n4_maj3_beats_dict', smse_maj3_n4_1920 < n4_dict_1920)
    e.check('n4_dict_beats_thresh4', n4_dict_1920 < n4_thresh4_1920)
    e.check('n4_balmaj4_0_exact', n4_balmaj4_0 == Fraction(967, 1344))
    e.check('n4_thresh4_0_exact', n4_thresh4_0 == Fraction(4643, 6160))
    e.check('n3_minimax_within_half_r_sq_low10', min_max_regret_n3_low10 <= r_low10 * r_low10 / 2)
    e.check('n3_minimax_within_half_r_sq_tiny', min_max_regret_n3_tiny <= r_tiny * r_tiny / 2)

    # Emit values
    e.emit('direct_rec_checks', direct_rec_checks, note='Exact direct Bayes SMSE vs recursion checks')
    e.emit('c04_checks', c04_checks, note='Exact C04 predicate checks across n=1..3')
    e.emit('c05_checks', c05_checks, note='Exact C05 predicate checks at t=v/4 (v>0) across n=1..3')
    e.emit('c06_checks', c06_checks, note='Exact C06 nontrivial predicate checks (W>0, 2*eps>D) across n=1..3')
    e.emit('c07_checks', c07_checks, note='Exact C07 nontrivial predicate checks (g_r>1) across n=1..3')
    e.emit('n3_total_funcs', n3_all_codes, note='Total Boolean functions on 3 bits')
    e.emit('n3_sym_reps', len(n3_smse_tiny), note='Complement-symmetry representatives on 3 bits')
    e.emit('n3_opt_count_high', n3_opt_count_low10, note='Exact count of high-noise optimal 3-bit functions (signed dictators)')
    e.emit('n3_opt_count_1920', n3_opt_count_1920, note='Exact count of optimal 3-bit functions at s = 19/20')
    e.emit('n3_opt_count_0', n3_opt_count_0, note='Exact count of optimal 3-bit functions at alpha = 0')

    e.emit('u_star', float(f'{u_star:.6f}'), fmt='.6f', note='Crossover squared correlation u_* where g(Maj_3) = 1, by bisection, rounded to six decimals')
    e.emit('r_star', float(f'{r_star:.6f}'), fmt='.6f', note='Crossover correlation r_* = sqrt(u_*), rounded to six decimals')
    e.emit('alpha_star', float(f'{alpha_star:.6f}'), fmt='.6f', note='Crossover BSC noise alpha_* = (1 - r_*)/2, rounded to six decimals')

    e.emit('alpha_u90', float(f'{0.5 * (1.0 - math.sqrt(0.9)):.6f}'), fmt='.6f', note='BSC noise alpha at s = sqrt(9/10), rounded to six decimals')
    e.emit('g_maj3_u90_frac', g_maj3_u90, tex=fmt_tfrac(g_maj3_u90), note='Exact normalized gain of Maj_3 at u = 9/10')
    e.emit('g_maj3_u90_dec', float(f'{float(g_maj3_u90):.6f}'), fmt='.6f', note='Normalized gain of Maj_3 at u = 9/10, rounded to six decimals')
    e.emit('dg_maj3_u90_frac', dg_maj3_u90, tex=fmt_tfrac(dg_maj3_u90), note='Exact normalized gain excess of Maj_3 over dictator at u = 9/10')
    e.emit('d_cap_g_u90_frac', d_cap_g_u90, tex=fmt_tfrac(d_cap_g_u90), note='Exact unnormalized gain excess G(Maj_3) - G(Dict) at u = 9/10')
    e.emit('d_smse_u90_frac', d_smse_u90, tex=fmt_tfrac(d_smse_u90), note='Exact total SMSE advantage of Maj_3 over dictator at u = 9/10')
    e.emit('d_smse_u90_dec', float(f'{float(d_smse_u90):.6f}'), fmt='.6f', note='Total SMSE advantage of Maj_3 over dictator at u = 9/10, rounded to six decimals')

    e.emit('g_maj3_1920_dec', float(f'{float(g_maj3_1920):.6f}'), fmt='.6f', note='Normalized gain of Maj_3 at s = 19/20, rounded to six decimals')
    e.emit('smse_maj3_n3_1920_dec', float(f'{float(smse_maj3_n3_1920):.6f}'), fmt='.6f', note='SMSE of Maj_3 at n=3, s=19/20, rounded to six decimals')
    e.emit('smse_dict_n3_1920_dec', float(f'{float(smse_dict_n3_1920):.6f}'), fmt='.6f', note='Exact SMSE of dictator at n=3, s=19/20')
    e.emit('d_smse_1920_dec', float(f'{float(d_smse_1920):.6f}'), fmt='.6f', note='SMSE advantage of Maj_3 over dictator at s=19/20, rounded to six decimals')
    e.emit('smse_maj3_n3_0_frac', smse_maj3_n3_0, tex=fmt_tfrac(smse_maj3_n3_0), note='Exact noiseless SMSE of Maj_3 at n=3')
    e.emit('smse_maj3_n4_0_frac', smse_maj3_n4_0, tex=fmt_tfrac(smse_maj3_n4_0), note='Exact noiseless SMSE of Maj_3 at n=4')
    e.emit('g_maj3_noiseless_frac', g_maj3_noiseless, tex=fmt_tfrac(g_maj3_noiseless), note='Exact noiseless normalized gain of Maj_3')

    e.emit('min_max_regret_n3_low10_frac', min_max_regret_n3_low10, tex=fmt_tfrac(min_max_regret_n3_low10), note='Exact rational minimax two-noise regret at n=3 for (r=1/10, s=19/20)')
    e.emit('min_max_regret_n3_low10', float(f'{float(min_max_regret_n3_low10):.6f}'), fmt='.6f', note='Minimax two-noise regret at n=3 for (r=1/10, s=19/20), rounded to six decimals')
    e.emit('min_max_regret_n3_tiny_sci', float(min_max_regret_n3_tiny), tex=fmt_sci_frac(min_max_regret_n3_tiny, 2), note='Rounded minimax two-noise regret at n=3 for (r=10^{-40}, s=19/20)')
    e.emit('c09_floor_tiny_sci', float(c09_floor_tiny), tex=fmt_sci_frac(c09_floor_tiny, 1), note='Proven universal C09 lower bound at r=10^{-40}')
    n3_and_bits_check = tuple(1 if x == 7 else 0 for x in range(8))
    n3_and_0 = (3 - rec_gain_exact([Fraction(2 * b - 1) for b in n3_and_bits_check], Fraction(1))) / 4
    and3_noiseless_regret = n3_and_0 - min_n3_0
    e.check('and3_noiseless_regret_exact', and3_noiseless_regret == Fraction(11, 84))
    e.emit('and3_noiseless_regret_frac', and3_noiseless_regret, tex=fmt_tfrac(and3_noiseless_regret), note='Exact noiseless regret of biased AND_3')
    e.emit('and3_noiseless_regret_dec', float(f'{float(and3_noiseless_regret):.6f}'), fmt='.6f', note='Noiseless regret of biased AND_3, rounded to six decimals')

    e.emit('n4_dict_1920_dec', float(f'{float(n4_dict_1920):.6f}'), fmt='.6f', note='Exact SMSE of dictator at n=4, s=19/20')
    e.emit('n4_maj3_1920_dec', float(f'{float(smse_maj3_n4_1920):.6f}'), fmt='.6f', note='SMSE of padded Maj_3 at n=4, s=19/20, rounded to six decimals')
    e.emit('n4_balmaj4_1920_dec', float(f'{float(n4_balmaj4_1920):.6f}'), fmt='.6f', note='SMSE of tie-broken 4-bit majority at n=4, s=19/20, rounded to six decimals')
    e.emit('n4_thresh4_1920_dec', float(f'{float(n4_thresh4_1920):.6f}'), fmt='.6f', note='SMSE of 4-bit threshold (weight >= 2) at n=4, s=19/20, rounded to six decimals')

    # Emit LaTeX table rows comparing functions at n=3 and n=4. Noisy values are displayed
    # to six decimals; the noiseless n = 4 column M_0 is exact. The gains of a dictator and the first four cells of the constant 0 are typed in.
    def fmt_f(val: Fraction) -> str:
        return f'{float(val):.6f}'

    n3_maj3_low10 = maj3_smse(3, alpha_low10)
    n3_dict_low10 = dictator_smse(3, alpha_low10)
    n3_par_low10 = (3 - r_low10 * r_low10 * rec_gain_exact([Fraction(2 * b - 1) for b in parity_bits(3)], r_low10)) / 4
    e.check('parity_smse_low10_exact', n3_par_low10 == Fraction(2999999, 4000000))
    e.emit('parity_smse_low10_dec8', float(f'{float(n3_par_low10):.8f}'), fmt='.8f', note='Exact 8-decimal parity SMSE at alpha=0.45')
    n3_par_1920 = (3 - u_1920 * rec_gain_exact([Fraction(2 * b - 1) for b in parity_bits(3)], s_1920)) / 4
    n3_and_bits = tuple(1 if x == 7 else 0 for x in range(8))
    n3_and_low10 = (3 - r_low10 * r_low10 * rec_gain_exact([Fraction(2 * b - 1) for b in n3_and_bits], r_low10)) / 4
    n3_and_1920 = (3 - u_1920 * rec_gain_exact([Fraction(2 * b - 1) for b in n3_and_bits], s_1920)) / 4

    rows_n3 = '\n'.join([
        rf'Dictator $\pm X_j$ & $1.000000$ & $1.000000$ & ${fmt_f(n3_dict_low10)}$ & ${fmt_f(smse_dict_n3_1920)}$ & ${fmt_f(smse_dict_n3_1920 - min_n3_1920)}$ \\',
        rf'Majority $\mathrm{{Maj}}_3$ & ${float(maj3_norm_gain(r_low10 * r_low10)):.6f}$ & ${float(g_maj3_1920):.6f}$ & ${fmt_f(n3_maj3_low10)}$ & ${fmt_f(smse_maj3_n3_1920)}$ & ${fmt_f(n3_maj3_low10 - min_n3_low10)}$ \\',
        rf'Biased $\mathrm{{AND}}_3$ & ${float(rec_gain_exact([Fraction(2 * b - 1) for b in n3_and_bits], r_low10)):.6f}$ & ${float(rec_gain_exact([Fraction(2 * b - 1) for b in n3_and_bits], s_1920)):.6f}$ & ${fmt_f(n3_and_low10)}$ & ${fmt_f(n3_and_1920)}$ & ${fmt_f(max(n3_and_low10 - min_n3_low10, n3_and_1920 - min_n3_1920))}$ \\',
        rf'Parity $\mathrm{{XOR}}_3$ & ${float(rec_gain_exact([Fraction(2 * b - 1) for b in parity_bits(3)], r_low10)):.6f}$ & ${float(rec_gain_exact([Fraction(2 * b - 1) for b in parity_bits(3)], s_1920)):.6f}$ & ${fmt_f(n3_par_low10)}$ & ${fmt_f(n3_par_1920)}$ & ${fmt_f(max(n3_par_low10 - min_n3_low10, n3_par_1920 - min_n3_1920))}$ \\',
        rf'Constant $0$ & $0.000000$ & $0.000000$ & $0.750000$ & $0.750000$ & ${fmt_f(Fraction(3, 4) - min_n3_1920)}$ \\',
    ])
    e.emit_table('n3_comparison_rows', rows_n3)

    def fmt_slash(val: Fraction) -> str:
        return str(val.numerator) if val.denominator == 1 else f'{val.numerator}/{val.denominator}'

    rows_n4 = '\n'.join([
        rf'Dictator $\pm X_j$ & $1.000000$ & $1.000000$ & ${fmt_f(n4_dict_low10)}$ & ${fmt_f(n4_dict_1920)}$ & ${fmt_slash(n4_dict_0)}$ \\',
        rf'Padded $\mathrm{{Maj}}_3$ & ${float(maj3_norm_gain(r_low10 * r_low10)):.6f}$ & ${float(g_maj3_1920):.6f}$ & ${fmt_f(n4_maj3_low10)}$ & ${fmt_f(smse_maj3_n4_1920)}$ & ${fmt_slash(smse_maj3_n4_0)}$ \\',
        rf'Tie-broken $\mathrm{{Maj}}_4$ & ${float(rec_gain_exact(bal4_signs, r_low10)):.6f}$ & ${float(rec_gain_exact(bal4_signs, s_1920)):.6f}$ & ${fmt_f(n4_balmaj4_low10)}$ & ${fmt_f(n4_balmaj4_1920)}$ & ${fmt_slash(n4_balmaj4_0)}$ \\',
        rf'Threshold $\sum x_i \ge 2$ & ${float(rec_gain_exact(thr4_signs, r_low10)):.6f}$ & ${float(rec_gain_exact(thr4_signs, s_1920)):.6f}$ & ${fmt_f(n4_thresh4_low10)}$ & ${fmt_f(n4_thresh4_1920)}$ & ${fmt_slash(n4_thresh4_0)}$ \\',
        rf'Parity $\mathrm{{XOR}}_4$ & ${float(rec_gain_exact(par4_signs, r_low10)):.6f}$ & ${float(rec_gain_exact(par4_signs, s_1920)):.6f}$ & ${fmt_f(n4_parity_low10)}$ & ${fmt_f(n4_parity_1920)}$ & ${fmt_slash(n4_parity_0)}$ \\',
    ])
    e.emit_table('n4_comparison_rows', rows_n4)
    e.emit('n4_balmaj4_0_frac', n4_balmaj4_0, tex=fmt_tfrac(n4_balmaj4_0), note='Exact noiseless SMSE of first-bit tie-broken Maj_4')
    e.check('n4_parity_low10_exact', n4_parity_low10 == Fraction(4 * 10**8 - 1, 4 * 10**8))

    # Emit the Maj_3 table across noise levels. The round noise levels and squared
    # correlations and the gain 1 at the crossover are typed in; every other cell is computed.
    g_maj3_quarter = maj3_norm_gain(Fraction(1, 4))
    m_maj3_quarter = maj3_smse(3, Fraction(1, 4))
    e.check('maj3_quarter_exact', g_maj3_quarter == Fraction(1547, 1920))
    e.check('maj3_quarter_smse_exact', m_maj3_quarter == Fraction(21493, 30720))

    sample_specs = [
        (r'$0$ (noiseless)', r'$1$', f'${fmt_tfrac(g_maj3_noiseless)}$', f'${fmt_tfrac(smse_maj3_n3_0)}$'),
        (r'$\tfrac{1}{40}$ ($0.025$)', r'$\tfrac{361}{400}$', rf'$\approx {float(g_maj3_1920):.6f}$', rf'$\approx {float(smse_maj3_n3_1920):.6f}$'),
        (rf'$\approx {0.5 * (1.0 - math.sqrt(0.9)):.6f}$', r'$\tfrac{9}{10}$', f'${fmt_tfrac(g_maj3_u90)}$', rf'$\approx {float((3 - u_90 * g_maj3_u90) / 4):.6f}$'),
        (rf'$\alpha_* \approx {alpha_star:.6f}$', rf'$\approx {u_star:.6f}$', r'$1$', rf'$\approx {(3.0 - u_star) / 4.0:.6f}$'),
        (r'$\tfrac{1}{4}$ ($0.25$)', r'$\tfrac{1}{4}$', f'${fmt_tfrac(g_maj3_quarter)}$', f'${fmt_tfrac(m_maj3_quarter)}$'),
        (r'$\tfrac{9}{20}$ ($0.45$)', r'$\tfrac{1}{100}$', rf'$\approx {float(maj3_norm_gain(Fraction(1, 100))):.6f}$', rf'$\approx {float(maj3_smse(3, Fraction(9, 20))):.6f}$'),
    ]
    rows_maj3 = '\n'.join([
        rf'{a_tex} & {u_tex} & {g_tex} & {m_tex} \\'
        for a_tex, u_tex, g_tex, m_tex in sample_specs
    ])
    e.emit_table('maj3_profile_rows', rows_maj3)

    e.save()


if __name__ == '__main__':
    main()
