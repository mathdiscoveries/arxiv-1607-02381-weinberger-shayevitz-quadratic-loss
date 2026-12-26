#!/usr/bin/env python3
"""Generate quantitative two-panel figure: exact SMSE regret vs alpha & Maj_3 excess."""

from __future__ import annotations

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt


def rec_gain_float(vals: np.ndarray, r: float) -> float:
    if vals.size == 1:
        return 0.0
    half = vals.size // 2
    a = 0.5 * (vals[:half] + vals[half:])
    b = 0.5 * (vals[:half] - vals[half:])
    m = float(np.mean(a))
    d = float(np.mean(b))
    denom = 1.0 - m * m
    step = 0.0 if denom <= 1e-15 else (d * d) / denom
    return step + 0.5 * (rec_gain_float(a + r * b, r) + rec_gain_float(a - r * b, r))


def maj3_g_from_u(u: np.ndarray) -> np.ndarray:
    return 0.25 + 1.0 / (4.0 - u) + (2.0 + u + u * u) / 8.0


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    out_png = out_dir / 'crossover_and_regret.png'

    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'mathtext.fontset': 'dejavusans',
        'axes.edgecolor': '#334155',
        'axes.linewidth': 0.9,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 3.15), dpi=300, facecolor='white')
    plt.subplots_adjust(left=0.075, right=0.98, top=0.87, bottom=0.17, wspace=0.25)

    navy = '#1B365D'
    teal = '#0F766E'
    gold = '#C58B2B'
    crimson = '#B91C1C'
    light_bg = '#F8FAFC'

    # --- Panel A: Sampled n = 3 SMSE Regret M_alpha(f) - M_alpha^* across alpha ---
    ax1.set_facecolor(light_bg)
    ax1.set_title(r'A. Sampled $n = 3$ Regret Curves (80-Point Envelope)',
                  fontsize=8.8, fontweight='bold', color=navy, loc='left', pad=6)

    alphas = np.linspace(0.0, 0.48, 80)
    # All 128 symmetry reps for n = 3
    all_tables = [
        np.array([2.0 * ((code >> x) & 1) - 1.0 for x in range(8)], dtype=float)
        for code in range(128)
    ]
    dict_tab = np.array([2.0 * ((x >> 2) & 1) - 1.0 for x in range(8)], dtype=float)
    maj3_tab = np.array([1.0 if bin(x).count('1') >= 2 else -1.0 for x in range(8)], dtype=float)
    and3_tab = np.array([1.0 if x == 7 else -1.0 for x in range(8)], dtype=float)

    reg_dict, reg_maj3, reg_and3 = [], [], []
    for a in alphas:
        r = 1.0 - 2.0 * a
        u = r * r
        best_g = max(rec_gain_float(t, r) for t in all_tables)
        g_d = 1.0
        g_m = float(maj3_g_from_u(np.array([u]))[0])
        g_and = rec_gain_float(and3_tab, r)
        reg_dict.append(0.25 * u * (best_g - g_d))
        reg_maj3.append(0.25 * u * (best_g - g_m))
        reg_and3.append(0.25 * u * (best_g - g_and))

    ax1.plot(alphas, reg_dict, color=navy, lw=2.0, label=r'Signed dictator $\pm X_j$')
    ax1.plot(alphas, reg_maj3, color=teal, lw=2.0, ls='--', label=r'Three-bit majority $\mathrm{Maj}_3$')
    ax1.plot(alphas, reg_and3, color=gold, lw=1.6, ls=':', label=r'Biased $\mathrm{AND}_3$')

    # Mark alpha_* where dictator and Maj_3 cross
    lo, hi = 0.0, 1.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if mid**3 - 3.0 * mid**2 - 8.0 * mid + 8.0 > 0:
            lo = mid
        else:
            hi = mid
    alpha_star = 0.5 * (1.0 - np.sqrt(0.5 * (lo + hi)))
    ax1.axvline(alpha_star, color=crimson, lw=1.1, ls='-.', alpha=0.8)
    ax1.text(alpha_star + 0.014, 0.112, rf'Pairwise $\alpha_* \approx {alpha_star:.3f}$',
             fontsize=7.5, color=crimson, fontweight='bold')

    ax1.set_xlim(0.0, 0.48)
    ax1.set_ylim(-0.004, 0.145)
    ax1.set_xlabel(r'Channel crossover probability $\alpha$', fontsize=8.2, color='#1E293B')
    ax1.set_ylabel(r'Sampled SMSE regret $M_\alpha(f) - M_\alpha^*$', fontsize=8.2, color='#1E293B')
    ax1.tick_params(labelsize=7.5)
    ax1.grid(True, ls='--', lw=0.45, color='#CBD5E1', alpha=0.8)
    ax1.legend(loc='upper right', fontsize=7.4, frameon=True, facecolor='white', edgecolor='#CBD5E1')

    # --- Panel B: Exact Maj_3 Excess over Dictator in u = r^2 ---
    ax2.set_facecolor(light_bg)
    ax2.set_title(r'B. Pairwise $\mathrm{Maj}_3$ Excess $\Delta g(u) = g_{\sqrt{u}}(\mathrm{Maj}_3) - 1$',
                  fontsize=8.8, fontweight='bold', color=navy, loc='left', pad=6)

    us = np.linspace(0.0, 1.0, 400)
    dg = maj3_g_from_u(us) - 1.0
    u_star = 0.5 * (lo + hi)

    ax2.axhline(0.0, color=navy, lw=1.1, ls='--')
    ax2.fill_between(us, 0.0, dg, where=(dg >= 0), color='#CCFBF1', alpha=0.75, label=r'$\mathrm{Maj}_3$ beats dictator')
    ax2.fill_between(us, 0.0, dg, where=(dg < 0), color='#DBEAFE', alpha=0.65, label=r'Dictator beats $\mathrm{Maj}_3$')
    ax2.plot(us, dg, color=teal, lw=2.1)

    # Mark exact benchmark points: u_*, u = 9/10, u = 361/400, u = 1
    pts = [
        (u_star, 0.0, rf'$u_* \approx {u_star:.4f}$', (0.38, 0.035), crimson),
        (0.9, 901.0 / 24800.0, r'$u=\frac{9}{10}$: $+\frac{901}{24800}$', (0.52, 0.068), navy),
        (1.0, 1.0 / 12.0, r'$u=1$: $+\frac{1}{12}$', (0.76, 0.092), teal),
    ]
    for ux, dy, txt, xy_txt, col in pts:
        ax2.scatter([ux], [dy], color=col, s=34, zorder=6)
        ax2.annotate(txt, xy=(ux, dy), xytext=xy_txt, fontsize=7.2, color=col, fontweight='bold',
                     arrowprops=dict(arrowstyle='->', color=col, lw=0.85))

    ax2.set_xlim(0.0, 1.03)
    ax2.set_ylim(-0.27, 0.115)
    ax2.set_xlabel(r'Squared correlation $u = (1 - 2\alpha)^2$ ($u=0$: right limit)', fontsize=8.0, color='#1E293B')
    ax2.set_ylabel(r'Normalized gain difference $\Delta g(u)$', fontsize=8.2, color='#1E293B')
    ax2.tick_params(labelsize=7.5)
    ax2.grid(True, ls='--', lw=0.45, color='#CBD5E1', alpha=0.8)
    ax2.legend(loc='lower right', fontsize=7.3, frameon=True, facecolor='white', edgecolor='#CBD5E1')

    fig.savefig(out_png, dpi=300, facecolor='white')
    plt.close(fig)
    print(f'Wrote {out_png}')


if __name__ == '__main__':
    main()
