#!/usr/bin/env python3
"""Generate Page-1 panoramic hero banner (3.7:1) for sequential quadratic prediction."""

from __future__ import annotations

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch


def rec_gain_float(vals: np.ndarray, r: float) -> float:
    """Exact finite recursion g_r(f) in float64."""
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


def maj3_g(r: np.ndarray) -> np.ndarray:
    u = r * r
    return 0.25 + 1.0 / (4.0 - u) + (2.0 + u + u * u) / 8.0


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    out_png = out_dir / 'hero_sequential_prediction_banner.png'

    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'mathtext.fontset': 'dejavusans',
        'axes.edgecolor': '#334155',
        'axes.linewidth': 0.9,
    })

    # Aspect ratio 3.7:1 (11.1 x 3.0 in at 300 DPI)
    fig = plt.figure(figsize=(11.1, 3.0), dpi=300, facecolor='white')
    gs = fig.add_gridspec(1, 3, width_ratios=[1.12, 1.24, 1.12], wspace=0.27,
                          left=0.055, right=0.988, top=0.84, bottom=0.18)

    navy = '#1B365D'
    teal = '#0F766E'
    gold = '#C58B2B'
    crimson = '#B91C1C'
    slate = '#475569'
    light_bg = '#F8FAFC'

    # --- Panel A: Two-noise gain tradeoff across all 256 3-bit Boolean functions ---
    ax_a = fig.add_subplot(gs[0, 0])
    ax_a.set_facecolor(light_bg)
    ax_a.set_title(r'A. All 256 3-Bit Functions ($r=10^{-3}$ vs. $s=19/20$)',
                   fontsize=8.2, fontweight='bold', color=navy, loc='left', pad=6)

    g_hi_pts, g_lo_pts = [], []
    for code in range(256):
        vals = np.array([2.0 * ((code >> x) & 1) - 1.0 for x in range(8)], dtype=float)
        g_hi_pts.append(rec_gain_float(vals, 1e-3))
        g_lo_pts.append(rec_gain_float(vals, 0.95))

    ax_a.scatter(g_hi_pts, g_lo_pts, s=16, color='#94A3B8', alpha=0.55,
                 edgecolors='#64748B', linewidths=0.35, zorder=2)

    # Shade forbidden simultaneous-optimum corner strictly above attainable dictator (1, 1)
    ax_a.axvspan(0.95, 1.07, ymin=0.885, ymax=1.0, color='#FEE2E2', alpha=0.72, zorder=1)
    g_maj3_95 = float(maj3_g(np.array([0.95]))[0])
    ax_a.scatter([1.0], [g_maj3_95], marker='X', s=62, color=crimson, zorder=6)
    ax_a.annotate('Unattainable\njoint optimum', xy=(0.985, g_maj3_95 + 0.012),
                  xytext=(0.12, 1.075), fontsize=6.5, color=crimson, fontweight='bold',
                  va='center',
                  arrowprops=dict(arrowstyle='->', color=crimson, lw=0.9,
                                  connectionstyle='arc3,rad=-0.10'))

    # Highlight Dictators & Maj_3 cleanly without touching any scatter dot
    ax_a.scatter([1.0], [1.0], s=58, color=navy, zorder=5, edgecolors='white', lw=0.7)
    ax_a.annotate(r'Dictators $\pm X_j$', xy=(0.985, 0.99), xytext=(0.48, 0.63),
                  fontsize=6.7, color=navy, fontweight='bold',
                  arrowprops=dict(arrowstyle='->', color=navy, lw=0.9))

    g_maj3_hi = float(maj3_g(np.array([1e-3]))[0])
    ax_a.scatter([g_maj3_hi], [g_maj3_95], s=58, color=teal, zorder=5, edgecolors='white', lw=0.7)
    ax_a.annotate(r'$\mathrm{Maj}_3$', xy=(g_maj3_hi - 0.015, g_maj3_95 - 0.01),
                  xytext=(0.46, 0.84), fontsize=7.0, color=teal, fontweight='bold',
                  arrowprops=dict(arrowstyle='->', color=teal, lw=0.9))

    ax_a.axhline(1.0, color=navy, lw=0.8, ls=':', alpha=0.6)
    ax_a.axvline(1.0, color=navy, lw=0.8, ls=':', alpha=0.6)
    ax_a.set_xlim(-0.04, 1.07)
    ax_a.set_ylim(-0.05, 1.16)
    ax_a.set_xlabel(r'High-noise gain $g_r(f)$ ($r = 10^{-3}$)', fontsize=7.5, color='#1E293B')
    ax_a.set_ylabel(r'Low-noise gain $g_s(f)$ ($s = 19/20$)', fontsize=7.5, color='#1E293B')
    ax_a.tick_params(labelsize=6.9)
    ax_a.grid(True, ls='--', lw=0.45, color='#CBD5E1', alpha=0.8)

    # --- Panel B: Exact normalized gain curves g_r(f) across r in (0, 1] ---
    ax_b = fig.add_subplot(gs[0, 1])
    ax_b.set_facecolor(light_bg)
    ax_b.set_title(r'B. Normalized Gain $g_r(f) = (n - 4 M_\alpha(f))/r^2$',
                   fontsize=8.5, fontweight='bold', color=navy, loc='left', pad=6)

    rs = np.linspace(0.01, 1.0, 400)
    g_m3 = maj3_g(rs)

    bm4 = np.array([
        1.0 if (bin(x).count('1') >= 3 or (bin(x).count('1') == 2 and ((x >> 3) & 1))) else -1.0
        for x in range(16)
    ])
    rs_c = np.linspace(0.02, 1.0, 90)
    g_bm4 = np.array([rec_gain_float(bm4, float(rv)) for rv in rs_c])

    r_win = np.sqrt(0.9)
    ax_b.axvspan(r_win, 1.0, color='#CCFBF1', alpha=0.62, zorder=1, label=r'Proven window $s^2 \geq 9/10$')
    ax_b.axhline(1.0, color=navy, lw=1.8, ls='--', zorder=3, label=r'Dictator $\pm X_j$ ($g_r \equiv 1$)')
    ax_b.plot(rs, g_m3, color=teal, lw=2.1, zorder=4, label=r'Three-bit $\mathrm{Maj}_3$')
    ax_b.plot(rs_c, g_bm4, color=gold, lw=1.6, ls='-.', zorder=3, label=r'4-bit balanced $\mathrm{Maj}_4$')

    lo, hi = 0.0, 1.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if mid**3 - 3.0 * mid**2 - 8.0 * mid + 8.0 > 0:
            lo = mid
        else:
            hi = mid
    r_star = np.sqrt(0.5 * (lo + hi))
    ax_b.scatter([r_star], [1.0], color=crimson, s=34, zorder=6)
    ax_b.annotate(rf'$r_* \approx {r_star:.3f}$', xy=(r_star - 0.01, 0.995),
                  xytext=(0.45, 0.935), fontsize=6.9, color=crimson, fontweight='bold',
                  arrowprops=dict(arrowstyle='->', color=crimson, lw=0.85))

    ax_b.set_xlim(0.0, 1.02)
    ax_b.set_ylim(0.72, 1.22)
    ax_b.set_xlabel(r'Channel correlation $r = 1 - 2\alpha$', fontsize=7.5, color='#1E293B')
    ax_b.set_ylabel(r'Normalized gain $g_r(f)$', fontsize=7.5, color='#1E293B')
    ax_b.tick_params(labelsize=6.9)
    ax_b.grid(True, ls='--', lw=0.45, color='#CBD5E1', alpha=0.8)
    ax_b.legend(loc='upper left', fontsize=5.8, frameon=True, facecolor='white',
                edgecolor='#CBD5E1', framealpha=0.96, handlelength=1.6,
                labelspacing=0.22, borderpad=0.30, ncol=1)

    # --- Panel C: Logarithm-Free Proof Architecture ---
    ax_c = fig.add_subplot(gs[0, 2])
    ax_c.set_xlim(0, 10)
    ax_c.set_ylim(0, 10)
    ax_c.axis('off')
    ax_c.set_title('C. Proof Chain (10/10 Pure-Kernel Lean 4)',
                   fontsize=8.5, fontweight='bold', color=navy, loc='left', pad=6)

    steps = [
        (7.75, 1.98, '#EFF6FF', navy,
         r'1. Exact Recursion (C01–C05)',
         r'$g_r \leq 2\sqrt{v}$; $g_r \leq \frac{W+r^2D}{v-2t}+\frac{2r^2v}{t^2}$ ($0<2t<v$)'),
        (5.25, 1.98, '#FEF3C7', gold,
         r'2. Moment Concentration (C06, C08)',
         r'$\mathbb{E}[L^6]\leq 15W^3 \Rightarrow \varepsilon \leq \frac{1}{2}(D+\frac{51\sqrt{D}}{2W})$ ($W>0$)'),
        (2.75, 1.98, '#F0FDFA', teal,
         r'3. Case B Cap vs. $\mathrm{Maj}_3$ (C03, C07; $\varepsilon\leq 10^{-6}$)',
         r'$g_s(f) \leq 1+4\sqrt{\varepsilon} \leq 1.004 < 1.03 < g_s(\mathrm{Maj}_3)$ ($s\in[\sqrt{0.9},1]$)'),
        (0.25, 1.98, '#FEF2F2', crimson,
         r'4. Regret Floor (C09–C10; $n\geq 3$, $0<r\leq 10^{-40}$)',
         r'$\max(\mathrm{reg}_{(1-r)/2}, \mathrm{reg}_{(1-s)/2}) \geq 10^{-20}r^2/4$ ($0<s\leq 1, s^2\geq\frac{9}{10}$)'),
    ]
    for y, h, fc, ec, title, desc in steps:
        rect = FancyBboxPatch((0.04, y), 9.92, h, boxstyle='round,pad=0.06,rounding_size=0.24',
                              facecolor=fc, edgecolor=ec, linewidth=1.25)
        ax_c.add_patch(rect)
        ax_c.text(0.24, y + h - 0.48, title, fontsize=6.7, fontweight='bold',
                  color=navy, va='center', ha='left')
        ax_c.text(0.24, y + 0.58, desc, fontsize=6.2, color='#1E293B',
                  va='center', ha='left')

    for y_top in (7.70, 5.20, 2.70):
        ax_c.annotate('', xy=(5.0, y_top - 0.44), xytext=(5.0, y_top),
                      arrowprops=dict(arrowstyle='->', color=slate, lw=1.2))

    fig.savefig(out_png, dpi=300, facecolor='white')
    plt.close(fig)
    print(f'Wrote {out_png}')


if __name__ == '__main__':
    main()
