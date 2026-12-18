/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import WeinbergerShayevitzQuadraticLoss.DirectToRec
public import WeinbergerShayevitzQuadraticLoss.Stability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems: High-Noise Stability, Two-Noise Separation, and Conjecture Resolution

Proves the remaining compared theorems (C04, C05, C07, C08, C09, C10) unconditionally
in pure-kernel Lean 4 with zero external hypotheses.
-/

@[expose] public section

namespace WeinbergerShayevitzQuadraticLoss

open scoped BigOperators

/-- `minSmse α n` is a lower bound on `smse α g` for every Boolean function `g`. -/
theorem minSmse_le (α : ℝ) {n : ℕ} (g : (Fin n → Bool) → Bool) :
    minSmse α n ≤ smse α g := by
  unfold minSmse
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ g))

/-- C04: Dimension-free variance bound `g_r(f) ≤ 2 √v` for every Boolean function `f`
and correlation `r ∈ (0, 1]`. -/
theorem gain_le_two_sqrt_var
    {n : ℕ} (f : (Fin n → Bool) → Bool) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    normGain r f ≤ 2 * Real.sqrt (boolVar f) := by
  rw [normGain_eq_recGain f hr0 hr1]
  exact recGain_le_two_sqrt_var (abs_le.mpr ⟨by linarith, hr1⟩) (isBoundedTable_boolToSign f)

/-- C05: Dimension-free high-noise denominator-control bound on normalized prediction gain. -/
theorem gain_high_noise_bound
    {n : ℕ} (f : (Fin n → Bool) → Bool) (r t : ℝ)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (ht0 : 0 < t) (htv : 2 * t < boolVar f) :
    normGain r f ≤
      (deg1Weight (boolToSign f) + r ^ 2 * highDegWeight f) / (boolVar f - 2 * t) +
      2 * r ^ 2 * boolVar f / t ^ 2 := by
  rw [normGain_eq_recGain f hr0 hr1]
  have hr : |r| ≤ 1 := abs_le.mpr ⟨by linarith, hr1⟩
  have hF : IsBoundedTable (boolToSign f) := isBoundedTable_boolToSign f
  have hμ : |cubeAvg (boolToSign f)| ≤ 1 := abs_cubeAvg_le_one hF
  have hK : 0 < 1 - (cubeAvg (boolToSign f)) ^ 2 - 2 * t := by
    unfold boolVar at htv; linarith
  have hdc := recGain_le_denom_control hr hμ ht0 hK hF
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hdc
  have hT1 : recT r (boolToSign f) ≤ deg1Weight (boolToSign f) + r ^ 2 * highDegWeight f := by
    have h := recT_le_deg1_add_sq_rem hr (boolToSign f)
    rwa [← boolVar_eq_tableVar f] at h
  have hT2 : recT r (boolToSign f) ≤ boolVar f := by
    have h := recT_le_tableVar hr (boolToSign f)
    rwa [← boolVar_eq_tableVar f] at h
  have h1 : recT r (boolToSign f) / (boolVar f - 2 * t) ≤
      (deg1Weight (boolToSign f) + r ^ 2 * highDegWeight f) / (boolVar f - 2 * t) :=
    div_le_div_of_nonneg_right hT1 (by linarith)
  have h2 : 2 * (r ^ 2 * recT r (boolToSign f)) / t ^ 2 ≤ 2 * r ^ 2 * boolVar f / t ^ 2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg t)
    nlinarith [sq_nonneg r]
  change recGain r (boolToSign f) ≤
    recT r (boolToSign f) / (boolVar f - 2 * t) +
    2 * (r ^ 2 * recT r (boolToSign f)) / t ^ 2 at hdc
  linarith

private theorem sqrt_add_sqrt_le_two_sqrt_avg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt u + Real.sqrt v ≤ 2 * Real.sqrt ((u + v) / 2) := by
  have h1 : 0 ≤ Real.sqrt u + Real.sqrt v := by positivity
  have h2 : 0 ≤ 2 * Real.sqrt ((u + v) / 2) := by positivity
  have hsq : (Real.sqrt u + Real.sqrt v) ^ 2 ≤ (2 * Real.sqrt ((u + v) / 2)) ^ 2 := by
    have hu2 : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu
    have hv2 : (Real.sqrt v) ^ 2 = v := Real.sq_sqrt hv
    have huv2 : (Real.sqrt ((u + v) / 2)) ^ 2 = (u + v) / 2 := Real.sq_sqrt (by linarith)
    nlinarith [sq_nonneg (Real.sqrt u - Real.sqrt v)]
  nlinarith

private theorem cubeAvg_restrict_sum_diff {n : ℕ} (j : Fin (n + 1))
    (φ : (Fin (n + 1) → Bool) → ℝ) :
    (cubeAvg (restrictCoord j true φ) + cubeAvg (restrictCoord j false φ)) / 2 = cubeAvg φ ∧
    (cubeAvg (restrictCoord j true φ) - cubeAvg (restrictCoord j false φ)) / 2 = deg1Coeff φ j := by
  constructor
  · unfold cubeAvg restrictCoord
    rw [sum_cube_insertNth j, pow_succ]
    ring
  · unfold deg1Coeff cubeAvg restrictCoord
    rw [sum_cube_insertNth j, pow_succ]
    simp only [Fin.insertNth_apply_same, bitSign, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
    rw [Finset.sum_neg_distrib]
    ring

/-- C07: Near-dictator upper bound `g_s(f) ≤ 1 + 4 √ε` at every correlation `s ∈ (0, 1]`. -/
theorem near_dictator_gain_bound
    {n : ℕ} (f : (Fin n → Bool) → Bool) (σ : Bool) (j : Fin n)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    normGain s f ≤ 1 + 4 * Real.sqrt (disagreementProb f (signedDictator σ j)) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ k =>
    rw [normGain_eq_recGain f hs0 hs1]
    have hs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, hs1⟩
    have hF : IsBoundedTable (boolToSign f) := isBoundedTable_boolToSign f
    have h1 := recGain_le_one_add_restrict j hs0 hs1 hF
    have hFt : IsBoundedTable (restrictCoord j true (boolToSign f)) :=
      fun z => hF (j.insertNth true z)
    have hFf : IsBoundedTable (restrictCoord j false (boolToSign f)) :=
      fun z => hF (j.insertNth false z)
    have ht := recGain_le_two_sqrt_var hs hFt
    have hf := recGain_le_two_sqrt_var hs hFf
    set mt : ℝ := cubeAvg (restrictCoord j true (boolToSign f))
    set mf : ℝ := cubeAvg (restrictCoord j false (boolToSign f))
    have hmt : |mt| ≤ 1 := abs_cubeAvg_le_one hFt
    have hmf : |mf| ≤ 1 := abs_cubeAvg_le_one hFf
    have hu0 : 0 ≤ 1 - mt ^ 2 := by have := abs_le.mp hmt; nlinarith
    have hv0 : 0 ≤ 1 - mf ^ 2 := by have := abs_le.mp hmf; nlinarith
    have hcs := sqrt_add_sqrt_le_two_sqrt_avg hu0 hv0
    have hsd := cubeAvg_restrict_sum_diff j (boolToSign f)
    set μ : ℝ := cubeAvg (boolToSign f)
    set aj : ℝ := deg1Coeff (boolToSign f) j
    have havg_sq : ((1 - mt ^ 2) + (1 - mf ^ 2)) / 2 = 1 - μ ^ 2 - aj ^ 2 := by
      have hmt_eq : mt = μ + aj := by linarith [hsd.1, hsd.2]
      have hmf_eq : mf = μ - aj := by linarith [hsd.1, hsd.2]
      rw [hmt_eq, hmf_eq]; ring
    set ε : ℝ := disagreementProb f (signedDictator σ j)
    have hε_eq : ε = (1 - bitSign σ * aj) / 2 := disagreementProb_signedDictator f σ j
    have ha_sq : aj ^ 2 = (1 - 2 * ε) ^ 2 := by
      have h1 : bitSign σ * aj = 1 - 2 * ε := by linarith
      have h2 : (bitSign σ) ^ 2 = 1 := bitSign_sq σ
      calc aj ^ 2 = (bitSign σ) ^ 2 * aj ^ 2 := by rw [h2, one_mul]
        _ = (bitSign σ * aj) ^ 2 := by ring
        _ = (1 - 2 * ε) ^ 2 := by rw [h1]
    have hε0 : 0 ≤ ε := by
      unfold ε disagreementProb
      exact cubeAvg_nonneg fun x => by split_ifs <;> norm_num
    have hle4ε : 1 - μ ^ 2 - aj ^ 2 ≤ 4 * ε := by
      rw [ha_sq]
      nlinarith [sq_nonneg μ, sq_nonneg ε]
    have hsqrt_le : Real.sqrt ((1 - mt ^ 2 + (1 - mf ^ 2)) / 2) ≤ 2 * Real.sqrt ε := by
      rw [havg_sq]
      calc Real.sqrt (1 - μ ^ 2 - aj ^ 2)
          ≤ Real.sqrt (4 * ε) := Real.sqrt_le_sqrt hle4ε
        _ = Real.sqrt (2 ^ 2 * ε) := by norm_num
        _ = 2 * Real.sqrt ε := by
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num)]
    linarith

/-- Reusable high-noise defect bound from `gain_high_noise_bound`: if `1 - δ ≤ g_r(f)` with
`0 ≤ δ ≤ 1/2`, `0 < r ≤ 1`, and `0 < t < 1/32`, then `1/16 ≤ boolVar f` and
`(1 - r²) * highDegWeight f ≤ 2t + δ + 2 r² / t²`. -/
theorem highDegWeight_bound_of_gain_ge {n : ℕ} (f : (Fin n → Bool) → Bool)
    {r δ t : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (ht0 : 0 < t) (ht1 : t < 1 / 32)
    (hg : 1 - δ ≤ normGain r f) :
    (1 : ℝ) / 16 ≤ boolVar f ∧
    (1 - r ^ 2) * highDegWeight f ≤ 2 * t + δ + 2 * r ^ 2 / t ^ 2 := by
  have hv_sqrt : (1 : ℝ) / 2 ≤ 2 * Real.sqrt (boolVar f) := by
    linarith [gain_le_two_sqrt_var f r hr0 hr1]
  have hv0 : 0 ≤ boolVar f := by
    unfold boolVar
    have := abs_le.mp (abs_cubeAvg_le_one (isBoundedTable_boolToSign f))
    nlinarith
  have hv_le1 : boolVar f ≤ 1 := by
    unfold boolVar; linarith [sq_nonneg (cubeAvg (boolToSign f))]
  have hv_ge : (1 : ℝ) / 16 ≤ boolVar f := by
    have h1 : (1 : ℝ) / 4 ≤ Real.sqrt (boolVar f) := by linarith
    have h2 : ((1 : ℝ) / 4) ^ 2 ≤ (Real.sqrt (boolVar f)) ^ 2 := by nlinarith
    rw [Real.sq_sqrt hv0] at h2
    linarith
  refine ⟨hv_ge, ?_⟩
  have htv : 2 * t < boolVar f := by linarith
  have hK : 0 < boolVar f - 2 * t := by linarith
  have hgb := gain_high_noise_bound f r t hr0 hr1 ht0 htv
  have hle : 1 - δ ≤
      (deg1Weight (boolToSign f) + r ^ 2 * highDegWeight f) / (boolVar f - 2 * t) +
      2 * r ^ 2 * boolVar f / t ^ 2 := le_trans hg hgb
  have hnum : deg1Weight (boolToSign f) + r ^ 2 * highDegWeight f =
      boolVar f - (1 - r ^ 2) * highDegWeight f := by
    unfold highDegWeight; ring
  rw [hnum] at hle
  have hmul : (1 - δ) * (boolVar f - 2 * t) ≤
      (boolVar f - (1 - r ^ 2) * highDegWeight f) +
      (2 * r ^ 2 * boolVar f / t ^ 2) * (boolVar f - 2 * t) := by
    have := mul_le_mul_of_nonneg_right hle (le_of_lt hK)
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hK)] at this
    exact this
  have hrem_le : (2 * r ^ 2 * boolVar f / t ^ 2) * (boolVar f - 2 * t) ≤ 2 * r ^ 2 / t ^ 2 := by
    have hvK : boolVar f * (boolVar f - 2 * t) ≤ 1 := by nlinarith
    have hr2t2 : 0 ≤ 2 * r ^ 2 / t ^ 2 := by positivity
    calc
      (2 * r ^ 2 * boolVar f / t ^ 2) * (boolVar f - 2 * t)
          = (2 * r ^ 2 / t ^ 2) * (boolVar f * (boolVar f - 2 * t)) := by ring
      _ ≤ (2 * r ^ 2 / t ^ 2) * 1 := mul_le_mul_of_nonneg_left hvK hr2t2
      _ = 2 * r ^ 2 / t ^ 2 := by ring
  nlinarith

/-- C08: Dimension-uniform high-noise stability near signed dictators for arbitrary
(including unbalanced) Boolean functions. -/
theorem high_noise_stability :
    ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (r : ℝ),
          0 < r → r ≤ δ →
          1 - δ ≤ normGain r f →
          ∃ (σ : Bool) (j : Fin n),
            disagreementProb f (signedDictator σ j) < ε := by
  intro ε hε
  set e : ℝ := min ε 1
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right ε 1
  have heε : e ≤ ε := min_le_left ε 1
  set d0 : ℝ := (e / 820) ^ 2
  have hd0_pos : 0 < d0 := by positivity
  have hd0_small : d0 ≤ 1 / 672400 := by
    dsimp [d0]; nlinarith
  set t : ℝ := d0 / 8
  set δ : ℝ := d0 ^ 2 / 64
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 / 32 := by dsimp [t]; linarith
  have hδ0 : 0 < δ := by positivity
  have hδ_le_d0 : δ ≤ d0 / 8 := by dsimp [δ]; nlinarith
  have hδ_le_half : δ ≤ 1 / 2 := by linarith
  have hδ_le_one : δ ≤ 1 := by linarith
  refine ⟨δ, hδ0, hδ_le_one, ?_⟩
  intro n f r hr0 hrδ hg
  have hr1 : r ≤ 1 := le_trans hrδ hδ_le_one
  have ⟨hv_ge, hD_ineq⟩ :=
    highDegWeight_bound_of_gain_ge f hr0 hr1 (le_of_lt hδ0) hδ_le_half ht0 ht1 hg
  have hr2_le : r ^ 2 ≤ δ ^ 2 := by nlinarith
  have h1mr2 : (1 : ℝ) / 2 ≤ 1 - r ^ 2 := by nlinarith
  have hratio : 2 * r ^ 2 / t ^ 2 ≤ d0 / 8 := by
    rw [div_le_iff₀ (sq_pos_of_pos ht0)]
    have h1 : 2 * r ^ 2 ≤ 2 * δ ^ 2 := by linarith
    have h2 : 2 * δ ^ 2 ≤ (d0 / 8) * t ^ 2 := by
      dsimp [δ, t]; nlinarith
    linarith
  have hD_le : highDegWeight f ≤ d0 := by
    have hD0 : 0 ≤ highDegWeight f := highDegWeight_nonneg f
    have hsum : 2 * t + δ + 2 * r ^ 2 / t ^ 2 ≤ d0 / 2 := by
      dsimp [t]; linarith
    nlinarith
  have hW_ge : (1 : ℝ) / 32 ≤ deg1Weight (boolToSign f) := by
    have : deg1Weight (boolToSign f) = boolVar f - highDegWeight f := by
      unfold highDegWeight; ring
    linarith
  have hW_pos : 0 < deg1Weight (boolToSign f) := by linarith
  obtain ⟨σ, j, hdis⟩ := dictator_disagreement_bound f hW_pos
  refine ⟨σ, j, ?_⟩
  have hsqrtD : Real.sqrt (highDegWeight f) ≤ e / 820 := by
    calc Real.sqrt (highDegWeight f)
        ≤ Real.sqrt d0 := Real.sqrt_le_sqrt hD_le
      _ = e / 820 := Real.sqrt_sq (by positivity)
  have hD_le_e : highDegWeight f ≤ e / 820 := by
    calc highDegWeight f ≤ (e / 820) ^ 2 := hD_le
      _ ≤ e / 820 := by nlinarith
  have hfrac : 51 * Real.sqrt (highDegWeight f) / (2 * deg1Weight (boolToSign f)) ≤
      816 * (e / 820) := by
    have h2W : (1 : ℝ) / 16 ≤ 2 * deg1Weight (boolToSign f) := by linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.sqrt_nonneg (highDegWeight f)]
  linarith

/-- C09: Explicit quantitative two-noise additive regret lower bound across all `n ≥ 3`,
all Boolean functions `f`, all `0 < r ≤ 10⁻⁴⁰`, and all `s ∈ (0, 1]` with `s² ≥ 9/10`
(in particular `s = 19/20` and `s = √(9/10)`). -/
theorem two_noise_regret_lower_bound
    {n : ℕ} (hn : 3 ≤ n) (f : (Fin n → Bool) → Bool)
    (r s : ℝ)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / (10 : ℝ) ^ 40)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hs2 : (9 : ℝ) / 10 ≤ s ^ 2) :
    (1 / (10 : ℝ) ^ 20) * r ^ 2 / 4 ≤
      max (smseRegret ((1 - r) / 2) f) (smseRegret ((1 - s) / 2) f) := by
  set δ : ℝ := 1 / (10 : ℝ) ^ 20
  have hδ_pos : 0 < δ := by positivity
  have hr_le1 : r ≤ 1 := le_trans hr1 (by norm_num)
  by_cases hlow : normGain r f < 1 - δ
  · -- Case A: Dictator beats `f` at correlation `r` by more than `δ r² / 4`.
    apply le_trans _ (le_max_left _ _)
    have hdict := smse_dictator (n := n) ⟨0, by omega⟩ true ((1 - r) / 2)
      (by linarith) (by linarith)
    have hr_corr : 1 - 2 * ((1 - r) / 2) = r := by ring
    rw [hr_corr] at hdict
    have hmin : minSmse ((1 - r) / 2) n ≤
        smse ((1 - r) / 2) (signedDictator true (⟨0, by omega⟩ : Fin n)) :=
      minSmse_le _ _
    have hgain : (n : ℝ) - 4 * smse ((1 - r) / 2) f < (1 - δ) * r ^ 2 := by
      unfold normGain at hlow
      exact (div_lt_iff₀ (sq_pos_of_pos hr0)).mp hlow
    unfold smseRegret
    linarith
  · -- Case B: High-noise stability forces `f` close to a signed dictator, so `Maj_3` beats `f` at `s`.
    push Not at hlow
    apply le_trans _ (le_max_right _ _)
    have hδ_half : δ ≤ 1 / 2 := by dsimp [δ]; norm_num
    have ht_lt : δ < 1 / 32 := by dsimp [δ]; norm_num
    have ⟨hv_ge, hD_ineq⟩ :=
      highDegWeight_bound_of_gain_ge f hr0 hr_le1 (le_of_lt hδ_pos) hδ_half hδ_pos ht_lt hlow
    have hr2_le : r ^ 2 ≤ 1 / (10 : ℝ) ^ 80 := by
      have : r ^ 2 ≤ (1 / (10 : ℝ) ^ 40) ^ 2 := by nlinarith
      linarith [show (1 / (10 : ℝ) ^ 40) ^ 2 = 1 / (10 : ℝ) ^ 80 by norm_num]
    have hD_le : highDegWeight f ≤ 1 / (10 : ℝ) ^ 18 := by
      have hD0 : 0 ≤ highDegWeight f := highDegWeight_nonneg f
      have h1 : 1 - r ^ 2 ≥ 1 - 1 / (10 : ℝ) ^ 80 := by linarith
      have h2 : 2 * r ^ 2 / δ ^ 2 ≤ 2 / (10 : ℝ) ^ 40 := by
        rw [div_le_iff₀ (sq_pos_of_pos hδ_pos)]
        have : (2 / (10 : ℝ) ^ 40) * δ ^ 2 = 2 / (10 : ℝ) ^ 80 := by dsimp [δ]; norm_num
        linarith
      have h3 : 2 * δ + δ + 2 * r ^ 2 / δ ^ 2 ≤ 3 / (10 : ℝ) ^ 20 + 2 / (10 : ℝ) ^ 40 := by
        dsimp [δ]; linarith
      have h4 : (1 - 1 / (10 : ℝ) ^ 80) * (1 / (10 : ℝ) ^ 18) ≥
          3 / (10 : ℝ) ^ 20 + 2 / (10 : ℝ) ^ 40 := by norm_num
      nlinarith
    have hW_ge : (1 : ℝ) / 32 ≤ deg1Weight (boolToSign f) := by
      have : deg1Weight (boolToSign f) = boolVar f - highDegWeight f := by
        unfold highDegWeight; ring
      have : (1 : ℝ) / 16 - 1 / (10 : ℝ) ^ 18 ≥ 1 / 32 := by norm_num
      linarith
    have hW_pos : 0 < deg1Weight (boolToSign f) := by linarith
    obtain ⟨σ, j, hdis⟩ := dictator_disagreement_bound f hW_pos
    set ε : ℝ := disagreementProb f (signedDictator σ j)
    have hsqrtD : Real.sqrt (highDegWeight f) ≤ 1 / (10 : ℝ) ^ 9 := by
      calc Real.sqrt (highDegWeight f)
          ≤ Real.sqrt (1 / (10 : ℝ) ^ 18) := Real.sqrt_le_sqrt hD_le
        _ = Real.sqrt ((1 / (10 : ℝ) ^ 9) ^ 2) := by norm_num
        _ = 1 / (10 : ℝ) ^ 9 := Real.sqrt_sq (by norm_num)
    have hfrac : 51 * Real.sqrt (highDegWeight f) / (2 * deg1Weight (boolToSign f)) ≤
        816 / (10 : ℝ) ^ 9 := by
      rw [div_le_iff₀ (by linarith)]
      have : (816 / (10 : ℝ) ^ 9) * (2 * deg1Weight (boolToSign f)) ≥
          (816 / (10 : ℝ) ^ 9) * (1 / 16) := by nlinarith
      have : (816 / (10 : ℝ) ^ 9) * (1 / 16) = 51 * (1 / (10 : ℝ) ^ 9) := by norm_num
      nlinarith
    have hε_le : ε ≤ 1 / (10 : ℝ) ^ 6 := by
      have : (1 / (10 : ℝ) ^ 18 + 816 / (10 : ℝ) ^ 9) / 2 ≤ 1 / (10 : ℝ) ^ 6 := by norm_num
      linarith
    have hsqrtε : Real.sqrt ε ≤ 1 / (10 : ℝ) ^ 3 := by
      calc Real.sqrt ε
          ≤ Real.sqrt (1 / (10 : ℝ) ^ 6) := Real.sqrt_le_sqrt hε_le
        _ = Real.sqrt ((1 / (10 : ℝ) ^ 3) ^ 2) := by norm_num
        _ = 1 / (10 : ℝ) ^ 3 := Real.sqrt_sq (by norm_num)
    have hgs_f : normGain s f ≤ 1004 / 1000 := by
      have hnd := near_dictator_gain_bound f σ j s hs0 hs1
      have : 1 + 4 * (1 / (10 : ℝ) ^ 3) = 1004 / 1000 := by norm_num
      linarith
    -- Lower bound `normGain s (maj3 hn)` using monotonicity on `u ∈ [9/10, 1]`
    have hmaj := smse_maj3 hn ((1 - s) / 2) (by linarith) (by linarith)
    have hs_corr : 1 - 2 * ((1 - s) / 2) = s := by ring
    dsimp only at hmaj
    rw [hs_corr] at hmaj
    have hu_le1 : s ^ 2 ≤ 1 := by nlinarith
    have hmaj_gain : (103 : ℝ) / 100 ≤
        1 / 4 + 1 / (4 - s ^ 2) + (2 + s ^ 2 + (s ^ 2) ^ 2) / 8 := by
      have h4u1 : 0 < 4 - s ^ 2 := by linarith
      have h4u2 : 4 - s ^ 2 ≤ 4 - 9 / 10 := by linarith
      have hinv : (1 : ℝ) / (4 - 9 / 10) ≤ 1 / (4 - s ^ 2) :=
        one_div_le_one_div_of_le h4u1 h4u2
      have hpoly : (2 + (9 : ℝ) / 10 + ((9 : ℝ) / 10) ^ 2) / 8 ≤
          (2 + s ^ 2 + (s ^ 2) ^ 2) / 8 := by nlinarith
      have hval : (103 : ℝ) / 100 ≤
          1 / 4 + 1 / (4 - 9 / 10) + (2 + (9 : ℝ) / 10 + ((9 : ℝ) / 10) ^ 2) / 8 := by norm_num
      linarith
    have hgain_f : (n : ℝ) - 4 * smse ((1 - s) / 2) f ≤ (1004 / 1000) * s ^ 2 := by
      unfold normGain at hgs_f
      exact (div_le_iff₀ (sq_pos_of_pos hs0)).mp hgs_f
    have hmin_s : minSmse ((1 - s) / 2) n ≤ smse ((1 - s) / 2) (maj3 hn) := minSmse_le _ _
    have hgap : (26 : ℝ) / 1000 * (9 / 10) / 4 ≤ smseRegret ((1 - s) / 2) f := by
      unfold smseRegret
      have hdiff_s : (26 : ℝ) / 1000 * s ^ 2 / 4 ≤
          smse ((1 - s) / 2) f - smse ((1 - s) / 2) (maj3 hn) := by
        nlinarith [sq_nonneg s]
      have hs_lb : (26 : ℝ) / 1000 * (9 / 10) / 4 ≤ (26 : ℝ) / 1000 * s ^ 2 / 4 := by nlinarith
      linarith
    have hdom : δ * r ^ 2 / 4 ≤ (26 : ℝ) / 1000 * (9 / 10) / 4 := by
      have : δ * (1 / (10 : ℝ) ^ 80) / 4 ≤ (26 : ℝ) / 1000 * (9 / 10) / 4 := by
        dsimp [δ]; norm_num
      nlinarith
    linarith

/-- C10: Headline resolution of Weinberger and Shayevitz's conjecture (`arXiv:1607.02381v1`
§V p. 16): no sequence of Boolean functions `f_n` simultaneously asymptotically minimizes
total sequential mean-squared error across all interior noise levels `α ∈ (0, 1/2)`. -/
theorem no_simultaneous_asymptotic_optimum
    (f : (n : ℕ) → (Fin n → Bool) → Bool) :
    ¬ (∀ α : ℝ, 0 < α → α < 1 / 2 →
      Filter.Tendsto (fun n => smseRegret α (f n)) Filter.atTop (nhds 0)) := by
  intro hall
  let r : ℝ := 1 / (10 : ℝ) ^ 40
  let s : ℝ := 19 / 20
  let α₁ : ℝ := (1 - r) / 2
  let α₂ : ℝ := (1 - s) / 2
  let c : ℝ := (1 / (10 : ℝ) ^ 20) * r ^ 2 / 4
  have hc : 0 < c := by dsimp [c, r]; positivity
  have h1 := hall α₁ (by dsimp [α₁, r]; norm_num) (by dsimp [α₁, r]; norm_num)
  have h2 := hall α₂ (by dsimp [α₂, s]; norm_num) (by dsimp [α₂, s]; norm_num)
  have hev1 : ∀ᶠ n in Filter.atTop, smseRegret α₁ (f n) < c :=
    h1.eventually (Iio_mem_nhds hc)
  have hev2 : ∀ᶠ n in Filter.atTop, smseRegret α₂ (f n) < c :=
    h2.eventually (Iio_mem_nhds hc)
  rw [Filter.eventually_atTop] at hev1 hev2
  obtain ⟨N₁, hN₁⟩ := hev1
  obtain ⟨N₂, hN₂⟩ := hev2
  let N : ℕ := max 3 (max N₁ N₂)
  have hN3 : 3 ≤ N := le_max_left _ _
  have hreg1 : smseRegret α₁ (f N) < c := hN₁ N (le_trans (le_max_left _ _) (le_max_right _ _))
  have hreg2 : smseRegret α₂ (f N) < c := hN₂ N (le_trans (le_max_right _ _) (le_max_right _ _))
  have hlb := two_noise_regret_lower_bound hN3 (f N) r s
    (by dsimp [r]; positivity) (le_refl r)
    (by dsimp [s]; norm_num) (by dsimp [s]; norm_num) (by dsimp [s]; norm_num)
  have hmax : max (smseRegret α₁ (f N)) (smseRegret α₂ (f N)) < c := max_lt hreg1 hreg2
  exact not_lt_of_ge hlb hmax

end WeinbergerShayevitzQuadraticLoss
