#!/usr/bin/env python3
"""Generate clean planar, zero-crossing Lean dependency DAG of C01-C10."""

from __future__ import annotations

from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    out_png = out_dir / 'proof_architecture.png'

    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'mathtext.fontset': 'dejavusans',
    })

    fig, ax = plt.subplots(figsize=(11.4, 4.45), dpi=300, facecolor='white')
    ax.set_xlim(0, 11.4)
    ax.set_ylim(0, 5.1)
    ax.axis('off')

    navy = '#1B365D'
    teal = '#0F766E'
    gold = '#C58B2B'
    crimson = '#B91C1C'
    slate = '#475569'

    headers = [
        (1.12, '1. Model & Exact Bridge'),
        (3.85, '2. Core Inequalities'),
        (6.75, '3. Shared Bridge & Competitors'),
        (9.85, '4. Main Theorems'),
    ]
    for cx, lbl in headers:
        ax.text(cx, 4.88, lbl, fontsize=8.8, fontweight='bold', color=navy,
                ha='center', va='center')

    # Planar zero-crossing layout faithful to Main.lean:
    # Col 1: C01
    # Col 2 (top->bot): C06 (standalone Fourier), C05 (denom control), C04 (variance)
    # Col 3 (top->bot): Shared quantitative core (24)+C06, C07 (near-dictator), C02 (dictator), C03 (Maj_3)
    # Col 4 (top->bot): C08 (high-noise stability), C09 (explicit regret floor), C10 (main conjecture)
    nodes = {
        'C01': (0.10, 1.50, 2.04, 1.20, '#EFF6FF', navy, 'solid',
                'C01: Bayes SMSE Form',
                'Bayes optimality & variance (2)\n[+ Identity (14): exact bridge\n$n-4M_\\alpha = r^2 g_r(F)$]'),

        'C06': (2.68, 3.66, 2.34, 0.92, '#FEF3C7', gold, 'solid',
                'C06: Dictator Concentration',
                r'$\varepsilon \leq \frac{1}{2}(D+\frac{51\sqrt{D}}{2W})$ ($W>0$)' + '\n(Stability.lean)'),
        'C05': (2.68, 2.48, 2.34, 0.92, '#FEF3C7', gold, 'solid',
                'C05: Denominator Control',
                r'$g_r \leq \frac{W+r^2D}{v-2t}+\frac{2r^2v}{t^2}$ ($0<2t<v$)' + '\n(RecursionBounds.lean)'),
        'C04': (2.68, 1.30, 2.34, 0.92, '#FEF3C7', gold, 'solid',
                r'C04: Variance Bound',
                r'$g_r(f) \leq 2\sqrt{v}$ (all $n, f, r\in(0,1]$)' + '\n(RecursionBounds.lean)'),

        'CORE': (5.58, 3.66, 2.34, 0.92, '#F8FAFC', slate, 'dashed',
                 'Shared Quantitative Core',
                 r'If $g_r\geq 1-\delta$ ($\delta\leq 1/2$): $v\geq 1/16$,' + '\n' + r'$(1-r^2)D\leq 2t+\delta+\frac{2r^2}{t^2}$ & C06'),
        'C07': (5.58, 2.50, 2.34, 0.90, '#F0FDFA', teal, 'solid',
                'C07: Near-Dictator Cap',
                r'$g_s(f) \leq 1 + 4\sqrt{\varepsilon}$ ($s\in(0,1]$)' + '\n(Main.lean)'),
        'C02': (5.58, 1.42, 2.34, 0.84, '#EFF6FF', navy, 'solid',
                'C02: Dictator SMSE',
                r'$M_\alpha(\pm X_j) = (n-r^2)/4$' + '\n(DirectToRec.lean)'),
        'C03': (5.58, 0.34, 2.34, 0.88, '#EFF6FF', navy, 'solid',
                r'C03: $\mathrm{Maj}_3$ SMSE ($n\geq 3$)',
                r'Exact (6) $\Rightarrow g_s(\mathrm{Maj}_3)\geq \frac{25701}{24800}$' + '\n' + r'($0<s\leq 1,\; s^2\geq 9/10$)'),

        'C08': (8.52, 3.66, 2.68, 0.92, '#F0FDFA', teal, 'solid',
                'C08: High-Noise Stability',
                r'$\forall e>0\,\exists\delta\in(0,1]$: $0<r\leq\delta$,' + '\n' + r'$g_r(f)\geq 1-\delta \Rightarrow \varepsilon < e$ ($\forall n,f$)'),
        'C09': (8.52, 1.96, 2.68, 1.28, '#FEF2F2', crimson, 'solid',
                'C09: Explicit Regret Floor',
                r'$\max(\mathrm{reg}_{(1-r)/2},\mathrm{reg}_{(1-s)/2})\geq \frac{10^{-20}r^2}{4}$'
                + '\n' + r'($n\geq 3$, $0<r\leq 10^{-40}$, $0<s\leq 1, s^2\geq \frac{9}{10}$)'),
        'C10': (8.52, 0.40, 2.68, 1.06, '#FEF2F2', crimson, 'solid',
                'C10: Main Conjecture',
                'No simultaneous asymptotic optimum\n' + r'across $\alpha\in(0,1/2)$ (Main.lean)'),
    }

    for _, (x, y, w, h, fc, ec, ls, title, sub) in nodes.items():
        rect = FancyBboxPatch(
            (x, y), w, h,
            boxstyle='round,pad=0.05,rounding_size=0.14',
            facecolor=fc, edgecolor=ec, linewidth=1.35, linestyle=ls, zorder=3,
        )
        ax.add_patch(rect)
        ax.text(x + w / 2, y + h - 0.23, title, fontsize=8.4, fontweight='bold',
                color=navy, ha='center', va='center', zorder=4)
        ax.text(x + w / 2, y + 0.33, sub, fontsize=7.65, color='#1E293B',
                ha='center', va='center', linespacing=1.22, zorder=4)

    def arrow(p0: tuple[float, float], p1: tuple[float, float], rad: float = 0.0) -> None:
        ax.annotate('', xy=p1, xytext=p0,
                    arrowprops=dict(arrowstyle='->', color=slate, lw=1.15,
                                    connectionstyle=f'arc3,rad={rad}'),
                    zorder=2)

    def poly_arrow(pts: list[tuple[float, float]]) -> None:
        if len(pts) >= 2:
            ax.plot([p[0] for p in pts[:-1]], [p[1] for p in pts[:-1]],
                    color=slate, lw=1.15, zorder=2, solid_joinstyle='round')
        ax.annotate('', xy=pts[-1], xytext=pts[-2],
                    arrowprops=dict(arrowstyle='->', color=slate, lw=1.15),
                    zorder=2)

    # Col 1 -> Col 2 (C01 -> C05, C04) and C04 -> C05 (soft-table bound in far-prefix case)
    arrow((2.16, 2.28), (2.64, 2.90), -0.06)
    arrow((2.16, 1.98), (2.64, 1.78), 0.0)
    arrow((3.85, 2.26), (3.85, 2.45), 0.0)

    # Col 1 -> Col 3 (C01 -> C02, C03 via clean bottom bus below C04, strictly y <= 1.76)
    poly_arrow([(1.12, 1.50), (1.12, 0.78), (5.26, 0.78), (5.26, 1.76), (5.54, 1.76)])
    poly_arrow([(5.26, 0.78), (5.54, 0.78)])

    # Col 2 -> Col 3 (100% disjoint zero-crossing orthogonal lanes!)
    # C06 -> CORE (y = 4.18)
    arrow((5.06, 4.18), (5.54, 4.18), 0.0)
    # C04 & C05 -> CORE via shared collector bus at x = 5.20 (y >= 2.10)
    ax.plot([5.06, 5.20], [2.94, 2.94], color=slate, lw=1.15, zorder=2)
    poly_arrow([(5.06, 2.10), (5.20, 2.10), (5.20, 3.92), (5.54, 3.92)])
    # C04 -> C07 via outer lane x = 5.38 (exits y = 1.92, strictly between 1.76 and 2.10)
    poly_arrow([(5.06, 1.92), (5.38, 1.92), (5.38, 2.95), (5.54, 2.95)])

    # Col 3 -> Col 4 (planar: CORE -> C08 & C09; C07, C02, C03 -> C09; C09 -> C10)
    arrow((7.96, 4.18), (8.48, 4.18), 0.0)
    arrow((7.96, 3.88), (8.48, 3.04), 0.06)
    arrow((7.96, 2.88), (8.48, 2.74), 0.0)
    arrow((7.96, 1.84), (8.48, 2.42), -0.05)
    poly_arrow([(7.96, 0.78), (8.24, 0.78), (8.24, 2.16), (8.48, 2.16)])

    # C09 -> C10
    arrow((9.85, 1.93), (9.85, 1.53), 0.0)

    # Footer
    ax.text(5.70, 0.11,
            'Lean 4.35.0 + Mathlib v4.35.0  |  10/10 compared statements unconditional  |  '
            '0 sorry (Solution/lib)  |  0 external hypotheses  |  147 axiom queries  |  52 Sanity tests',
            fontsize=7.3, color=slate, ha='center', va='center', style='italic')

    plt.subplots_adjust(left=0.01, right=0.99, top=0.98, bottom=0.02)
    fig.savefig(out_png, dpi=300, facecolor='white')
    plt.close(fig)
    print(f'Wrote {out_png}')


if __name__ == '__main__':
    main()
