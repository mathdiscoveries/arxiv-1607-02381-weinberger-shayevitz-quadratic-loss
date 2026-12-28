/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import WeinbergerShayevitzQuadraticLoss.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Recursion Bounds on Normalized Prediction Gain

Purely algebraic, logarithm-free bounds on the finite recursion `recGain r φ` for `|r| ≤ 1` and
bounded soft tables `φ : (Fin n → Bool) → ℝ` (`|φ x| ≤ 1`):
- Perspective convexity of `stepJ m d = d² / (1 - m²)` on `|m ± d| ≤ 1` and convexity of `recGain`;
- Exact-child comparison and the variance bound `recGain r φ ≤ 2 √(1 - (cubeAvg φ)²)`;
- Quadratic functional `recT r φ` (parallelogram law, scaling, `W ≤ U`, `T ≤ W + r²(U - W) ≤ U`);
- For `|r| ≤ 1`, `|μ| ≤ 1`, `m = cubeAvg φ`, `v = 1 - μ²` and `0 < 2t < v`,
  `recGain r φ ≤ recT r φ / (v - 2t) + 2((m - μ)² + r² recT r φ) / t²`.
-/

@[expose] public section

namespace WeinbergerShayevitzQuadraticLoss

open scoped BigOperators

/-- Predicate that a soft table takes values in `[-1, 1]`. -/
def IsBoundedTable {n : ℕ} (φ : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x : Fin n → Bool, |φ x| ≤ 1

/-- Even part `a(z) = (φ(true, z) + φ(false, z)) / 2` with respect to coordinate `0`. -/
noncomputable def splitA {n : ℕ} (φ : (Fin (n + 1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun z => (φ (Fin.cons true z) + φ (Fin.cons false z)) / 2

/-- Odd part `b(z) = (φ(true, z) - φ(false, z)) / 2` with respect to coordinate `0`. -/
noncomputable def splitB {n : ℕ} (φ : (Fin (n + 1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun z => (φ (Fin.cons true z) - φ (Fin.cons false z)) / 2

/-- Single-step normalized gain functional `J(m, d) = d² / (1 - m²)` (equals `0` at `|m| = 1`
under Lean's division convention `x / 0 = 0`). -/
noncomputable def stepJ (m d : ℝ) : ℝ :=
  d ^ 2 / (1 - m ^ 2)

/-- Recursive normalized prediction gain `g_r(φ)` on a soft table `φ : (Fin n → Bool) → ℝ`. -/
noncomputable def recGain (r : ℝ) : {n : ℕ} → ((Fin n → Bool) → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, φ =>
      stepJ (cubeAvg φ) (cubeAvg (splitB φ)) +
        (recGain r (fun z => splitA φ z + r * splitB φ z) +
         recGain r (fun z => splitA φ z - r * splitB φ z)) / 2

/-- Quadratic energy recursion `T_r(φ)`, replacing `stepJ m d` with `d²`. -/
noncomputable def recT (r : ℝ) : {n : ℕ} → ((Fin n → Bool) → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, φ =>
      (cubeAvg (splitB φ)) ^ 2 +
        (recT r (fun z => splitA φ z + r * splitB φ z) +
         recT r (fun z => splitA φ z - r * splitB φ z)) / 2

/-- Variance `U(φ) = E[φ²] - (E[φ])²` of a real-valued table on the Boolean cube. -/
noncomputable def tableVar {n : ℕ} (φ : (Fin n → Bool) → ℝ) : ℝ :=
  cubeAvg (fun x => (φ x) ^ 2) - (cubeAvg φ) ^ 2

/-! ### Basic properties of `cubeAvg`, `splitA`, `splitB` -/

theorem bitSign_sq (b : Bool) : (bitSign b) ^ 2 = 1 := by
  cases b <;> simp [bitSign]

theorem bitSign_abs (b : Bool) : |bitSign b| = 1 := by
  cases b <;> simp [bitSign]

theorem bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> simp [bitSign]

theorem isBoundedTable_boolToSign {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsBoundedTable (boolToSign f) := by
  intro x
  simp [boolToSign, bitSign_abs]

theorem cubeAvg_const {n : ℕ} (c : ℝ) :
    cubeAvg (fun _ : Fin n → Bool => c) = c := by
  unfold cubeAvg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2]

theorem cubeAvg_zero {n : ℕ} :
    cubeAvg (fun _ : Fin n → Bool => (0 : ℝ)) = 0 :=
  cubeAvg_const 0

theorem cubeAvg_add {n : ℕ} (φ ψ : (Fin n → Bool) → ℝ) :
    cubeAvg (fun x => φ x + ψ x) = cubeAvg φ + cubeAvg ψ := by
  unfold cubeAvg
  rw [Finset.sum_add_distrib, mul_add]

theorem cubeAvg_sub {n : ℕ} (φ ψ : (Fin n → Bool) → ℝ) :
    cubeAvg (fun x => φ x - ψ x) = cubeAvg φ - cubeAvg ψ := by
  unfold cubeAvg
  rw [Finset.sum_sub_distrib, mul_sub]

theorem cubeAvg_mul_left {n : ℕ} (c : ℝ) (φ : (Fin n → Bool) → ℝ) :
    cubeAvg (fun x => c * φ x) = c * cubeAvg φ := by
  unfold cubeAvg
  rw [← Finset.mul_sum]
  ring

theorem cubeAvg_mul_right {n : ℕ} (φ : (Fin n → Bool) → ℝ) (c : ℝ) :
    cubeAvg (fun x => φ x * c) = cubeAvg φ * c := by
  unfold cubeAvg
  rw [← Finset.sum_mul]
  ring

theorem cubeAvg_nonneg {n : ℕ} {φ : (Fin n → Bool) → ℝ} (h : ∀ x, 0 ≤ φ x) :
    0 ≤ cubeAvg φ := by
  unfold cubeAvg
  apply mul_nonneg
  · positivity
  · exact Finset.sum_nonneg fun x _ => h x

theorem cubeAvg_mono {n : ℕ} {φ ψ : (Fin n → Bool) → ℝ} (h : ∀ x, φ x ≤ ψ x) :
    cubeAvg φ ≤ cubeAvg ψ := by
  unfold cubeAvg
  apply mul_le_mul_of_nonneg_left
  · exact Finset.sum_le_sum fun x _ => h x
  · positivity

theorem abs_cubeAvg_le {n : ℕ} (φ : (Fin n → Bool) → ℝ) :
    |cubeAvg φ| ≤ cubeAvg (fun x => |φ x|) := by
  unfold cubeAvg
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n)]
  apply mul_le_mul_of_nonneg_left
  · exact Finset.abs_sum_le_sum_abs _ _
  · positivity

theorem abs_cubeAvg_le_one {n : ℕ} {φ : (Fin n → Bool) → ℝ} (hφ : IsBoundedTable φ) :
    |cubeAvg φ| ≤ 1 := by
  calc
    |cubeAvg φ| ≤ cubeAvg (fun x => |φ x|) := abs_cubeAvg_le φ
    _ ≤ cubeAvg (fun _ => (1 : ℝ)) := cubeAvg_mono hφ
    _ = 1 := cubeAvg_const 1

theorem sum_cube_succ {n : ℕ} (φ : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x : Fin (n + 1) → Bool, φ x =
      (∑ z : Fin n → Bool, φ (Fin.cons true z)) +
      (∑ z : Fin n → Bool, φ (Fin.cons false z)) := by
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem cubeAvg_succ {n : ℕ} (φ : (Fin (n + 1) → Bool) → ℝ) :
    cubeAvg φ =
      (cubeAvg (fun z => φ (Fin.cons true z)) +
       cubeAvg (fun z => φ (Fin.cons false z))) / 2 := by
  unfold cubeAvg
  rw [sum_cube_succ, pow_succ]
  ring

theorem cubeAvg_splitA {n : ℕ} (φ : (Fin (n + 1) → Bool) → ℝ) :
    cubeAvg (splitA φ) = cubeAvg φ := by
  rw [cubeAvg_succ]
  unfold splitA
  simp_rw [div_eq_mul_inv]
  rw [cubeAvg_mul_right, cubeAvg_add]

theorem splitA_add_splitB {n : ℕ} (φ : (Fin (n + 1) → Bool) → ℝ) (z : Fin n → Bool) :
    splitA φ z + splitB φ z = φ (Fin.cons true z) := by
  unfold splitA splitB
  ring

theorem splitA_sub_splitB {n : ℕ} (φ : (Fin (n + 1) → Bool) → ℝ) (z : Fin n → Bool) :
    splitA φ z - splitB φ z = φ (Fin.cons false z) := by
  unfold splitA splitB
  ring

theorem abs_avg_add_splitB_le_one {n : ℕ} {φ : (Fin (n + 1) → Bool) → ℝ} (hφ : IsBoundedTable φ) :
    |cubeAvg φ + cubeAvg (splitB φ)| ≤ 1 := by
  have h1 : cubeAvg φ + cubeAvg (splitB φ) = cubeAvg (fun z => φ (Fin.cons true z)) := by
    rw [← cubeAvg_splitA, ← cubeAvg_add]
    congr 1; funext z; exact splitA_add_splitB φ z
  rw [h1]
  exact abs_cubeAvg_le_one (fun z => hφ (Fin.cons true z))

theorem abs_avg_sub_splitB_le_one {n : ℕ} {φ : (Fin (n + 1) → Bool) → ℝ} (hφ : IsBoundedTable φ) :
    |cubeAvg φ - cubeAvg (splitB φ)| ≤ 1 := by
  have h1 : cubeAvg φ - cubeAvg (splitB φ) = cubeAvg (fun z => φ (Fin.cons false z)) := by
    rw [← cubeAvg_splitA, ← cubeAvg_sub]
    congr 1; funext z; exact splitA_sub_splitB φ z
  rw [h1]
  exact abs_cubeAvg_le_one (fun z => hφ (Fin.cons false z))

theorem isBoundedTable_child {n : ℕ} {φ : (Fin (n + 1) → Bool) → ℝ} (hφ : IsBoundedTable φ)
    {c : ℝ} (hc : |c| ≤ 1) :
    IsBoundedTable (fun z => splitA φ z + c * splitB φ z) := by
  intro z
  dsimp only
  have hlin : splitA φ z + c * splitB φ z =
      ((1 + c) / 2) * φ (Fin.cons true z) + ((1 - c) / 2) * φ (Fin.cons false z) := by
    unfold splitA splitB; ring
  rw [hlin]
  have hc1 : -1 ≤ c ∧ c ≤ 1 := abs_le.mp hc
  have h1 : |φ (Fin.cons true z)| ≤ 1 := hφ (Fin.cons true z)
  have h2 : |φ (Fin.cons false z)| ≤ 1 := hφ (Fin.cons false z)
  have hp1 : 0 ≤ (1 + c) / 2 := by linarith
  have hp2 : 0 ≤ (1 - c) / 2 := by linarith
  calc
    |((1 + c) / 2) * φ (Fin.cons true z) + ((1 - c) / 2) * φ (Fin.cons false z)|
        ≤ |((1 + c) / 2) * φ (Fin.cons true z)| + |((1 - c) / 2) * φ (Fin.cons false z)| :=
          abs_add_le _ _
    _ = ((1 + c) / 2) * |φ (Fin.cons true z)| + ((1 - c) / 2) * |φ (Fin.cons false z)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp1, abs_of_nonneg hp2]
    _ ≤ ((1 + c) / 2) * 1 + ((1 - c) / 2) * 1 := by nlinarith
    _ = 1 := by ring

theorem isBoundedTable_convex {n : ℕ} {φ ψ : (Fin n → Bool) → ℝ}
    (hφ : IsBoundedTable φ) (hψ : IsBoundedTable ψ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsBoundedTable (fun x => t * φ x + (1 - t) * ψ x) := by
  intro x
  have h1 := hφ x
  have h2 := hψ x
  have h1t : 0 ≤ 1 - t := by linarith
  calc
    |t * φ x + (1 - t) * ψ x|
        ≤ |t * φ x| + |(1 - t) * ψ x| := abs_add_le _ _
    _ = t * |φ x| + (1 - t) * |ψ x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg h1t]
    _ ≤ t * 1 + (1 - t) * 1 := by nlinarith
    _ = 1 := by ring

theorem recGain_const (r : ℝ) {n : ℕ} (c : ℝ) :
    recGain r (fun _ : Fin n → Bool => c) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [recGain]
    have hA : splitA (fun _ : Fin (k + 1) → Bool => c) = fun _ => c := by
      funext _; simp only [splitA]; ring
    have hB : splitB (fun _ : Fin (k + 1) → Bool => c) = fun _ => (0 : ℝ) := by
      funext _; simp only [splitB]; ring
    have hP : (fun z : Fin k → Bool =>
        splitA (fun _ : Fin (k + 1) → Bool => c) z +
        r * splitB (fun _ : Fin (k + 1) → Bool => c) z) = fun _ => c := by
      funext z; rw [hA, hB]; ring
    have hM : (fun z : Fin k → Bool =>
        splitA (fun _ : Fin (k + 1) → Bool => c) z -
        r * splitB (fun _ : Fin (k + 1) → Bool => c) z) = fun _ => c := by
      funext z; rw [hA, hB]; ring
    rw [hP, hM, hB, cubeAvg_zero, ih]
    simp [stepJ]

/-! ### Section 1: Perspective convexity and the variance bound for bounded tables with `|r| ≤ 1` -/

/-- Weighted quadratic perspective inequality: for `u₁, u₂ ≥ 0` with `u_i = 0 → d_i = 0`,
`(d₁ + d₂)² / (u₁ + u₂) ≤ d₁² / u₁ + d₂² / u₂`. -/
theorem quad_perspective_add {u₁ u₂ d₁ d₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (hz₁ : u₁ = 0 → d₁ = 0) (hz₂ : u₂ = 0 → d₂ = 0) :
    (d₁ + d₂) ^ 2 / (u₁ + u₂) ≤ d₁ ^ 2 / u₁ + d₂ ^ 2 / u₂ := by
  rcases eq_or_lt_of_le hu₁ with rfl | h1
  · have hd1 : d₁ = 0 := hz₁ rfl
    simp [hd1]
  · rcases eq_or_lt_of_le hu₂ with rfl | h2
    · have hd2 : d₂ = 0 := hz₂ rfl
      simp [hd2]
    · have h12 : 0 < u₁ + u₂ := by linarith
      rw [div_add_div _ _ (ne_of_gt h1) (ne_of_gt h2)]
      rw [div_le_div_iff₀ h12 (mul_pos h1 h2)]
      nlinarith [sq_nonneg (d₁ * u₂ - d₂ * u₁)]

/-- Convexity of the quadratic perspective `(t d₁ + (1 - t) d₂)² / (t u₁ + (1 - t) u₂)`. -/
theorem quad_perspective_convex {u₁ u₂ d₁ d₂ t : ℝ}
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (hz₁ : u₁ = 0 → d₁ = 0) (hz₂ : u₂ = 0 → d₂ = 0)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t * d₁ + (1 - t) * d₂) ^ 2 / (t * u₁ + (1 - t) * u₂) ≤
      t * (d₁ ^ 2 / u₁) + (1 - t) * (d₂ ^ 2 / u₂) := by
  have h1 := quad_perspective_add (u₁ := t * u₁) (u₂ := (1 - t) * u₂)
    (d₁ := t * d₁) (d₂ := (1 - t) * d₂)
    (mul_nonneg ht0 hu₁) (mul_nonneg (by linarith) hu₂)
    (fun h => by
      rcases mul_eq_zero.mp h with rfl | hu
      · simp
      · simp [hz₁ hu])
    (fun h => by
      rcases mul_eq_zero.mp h with ht | hu
      · simp [ht]
      · simp [hz₂ hu])
  have hterm1 : (t * d₁) ^ 2 / (t * u₁) = t * (d₁ ^ 2 / u₁) := by
    by_cases ht : t = 0
    · simp [ht]
    · field_simp [ht]
  have hterm2 : ((1 - t) * d₂) ^ 2 / ((1 - t) * u₂) = (1 - t) * (d₂ ^ 2 / u₂) := by
    by_cases ht : 1 - t = 0
    · simp [ht]
    · field_simp [ht]
  rw [hterm1, hterm2] at h1
  exact h1

/-- Decomposition `J(m, d) = (1/2) (d²/(1 + m) + d²/(1 - m))` when `|m ± d| ≤ 1`. -/
theorem stepJ_eq_half_sum {m d : ℝ} (hp : |m + d| ≤ 1) (hm : |m - d| ≤ 1) :
    stepJ m d = (d ^ 2 / (1 + m) + d ^ 2 / (1 - m)) / 2 := by
  have hmp : -1 ≤ m + d ∧ m + d ≤ 1 := abs_le.mp hp
  have hmm : -1 ≤ m - d ∧ m - d ≤ 1 := abs_le.mp hm
  by_cases h1 : 1 + m = 0
  · have hm1 : m = -1 := by linarith
    have hd : d = 0 := by linarith
    simp [stepJ, hm1, hd]
  · by_cases h2 : 1 - m = 0
    · have hm1 : m = 1 := by linarith
      have hd : d = 0 := by linarith
      simp [stepJ, hm1, hd]
    · have h12 : 1 - m ^ 2 = (1 + m) * (1 - m) := by ring
      unfold stepJ
      rw [h12]
      field_simp [h1, h2]
      ring

/-- Convexity of `stepJ` on the diamond `|m ± d| ≤ 1`. -/
theorem stepJ_convex {m₁ d₁ m₂ d₂ t : ℝ}
    (hp₁ : |m₁ + d₁| ≤ 1) (hm₁ : |m₁ - d₁| ≤ 1)
    (hp₂ : |m₂ + d₂| ≤ 1) (hm₂ : |m₂ - d₂| ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    stepJ (t * m₁ + (1 - t) * m₂) (t * d₁ + (1 - t) * d₂) ≤
      t * stepJ m₁ d₁ + (1 - t) * stepJ m₂ d₂ := by
  have h1p := abs_le.mp hp₁
  have h1m := abs_le.mp hm₁
  have h2p := abs_le.mp hp₂
  have h2m := abs_le.mp hm₂
  have hmp : |(t * m₁ + (1 - t) * m₂) + (t * d₁ + (1 - t) * d₂)| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have hmm : |(t * m₁ + (1 - t) * m₂) - (t * d₁ + (1 - t) * d₂)| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  rw [stepJ_eq_half_sum hmp hmm, stepJ_eq_half_sum hp₁ hm₁, stepJ_eq_half_sum hp₂ hm₂]
  have hplus := quad_perspective_convex
    (u₁ := 1 + m₁) (u₂ := 1 + m₂) (d₁ := d₁) (d₂ := d₂) (t := t)
    (by linarith) (by linarith)
    (fun h => by linarith) (fun h => by linarith) ht0 ht1
  have hminus := quad_perspective_convex
    (u₁ := 1 - m₁) (u₂ := 1 - m₂) (d₁ := d₁) (d₂ := d₂) (t := t)
    (by linarith) (by linarith)
    (fun h => by linarith) (fun h => by linarith) ht0 ht1
  have ha1 : t * (1 + m₁) + (1 - t) * (1 + m₂) = 1 + (t * m₁ + (1 - t) * m₂) := by ring
  have ha2 : t * (1 - m₁) + (1 - t) * (1 - m₂) = 1 - (t * m₁ + (1 - t) * m₂) := by ring
  rw [ha1] at hplus
  rw [ha2] at hminus
  linarith

/-- Convexity of `recGain r` in the bounded soft table `φ` for `|r| ≤ 1`. -/
theorem recGain_convex {r : ℝ} (hr : |r| ≤ 1) :
    ∀ {n : ℕ} {φ ψ : (Fin n → Bool) → ℝ},
      IsBoundedTable φ → IsBoundedTable ψ →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
        recGain r (fun x => t * φ x + (1 - t) * ψ x) ≤
          t * recGain r φ + (1 - t) * recGain r ψ
  | 0, _, _, _, _, _, _, _ => by simp [recGain]
  | k + 1, φ, ψ, hφ, hψ, t, ht0, ht1 => by
    let θ : (Fin (k + 1) → Bool) → ℝ := fun x => t * φ x + (1 - t) * ψ x
    change recGain r θ ≤ t * recGain r φ + (1 - t) * recGain r ψ
    simp only [recGain]
    have hθ_avg : cubeAvg θ = t * cubeAvg φ + (1 - t) * cubeAvg ψ := by
      simp only [θ, cubeAvg_add, cubeAvg_mul_left]
    have hθ_A : splitA θ = fun z => t * splitA φ z + (1 - t) * splitA ψ z := by
      funext z; simp only [θ, splitA]; ring
    have hθ_B : splitB θ = fun z => t * splitB φ z + (1 - t) * splitB ψ z := by
      funext z; simp only [θ, splitB]; ring
    have hθ_d : cubeAvg (splitB θ) = t * cubeAvg (splitB φ) + (1 - t) * cubeAvg (splitB ψ) := by
      rw [hθ_B, cubeAvg_add, cubeAvg_mul_left, cubeAvg_mul_left]
    have hJ : stepJ (cubeAvg θ) (cubeAvg (splitB θ)) ≤
        t * stepJ (cubeAvg φ) (cubeAvg (splitB φ)) +
        (1 - t) * stepJ (cubeAvg ψ) (cubeAvg (splitB ψ)) := by
      rw [hθ_avg, hθ_d]
      exact stepJ_convex
        (abs_avg_add_splitB_le_one hφ) (abs_avg_sub_splitB_le_one hφ)
        (abs_avg_add_splitB_le_one hψ) (abs_avg_sub_splitB_le_one hψ)
        ht0 ht1
    have hchild_p :
        (fun z => splitA θ z + r * splitB θ z) =
        fun z => t * (splitA φ z + r * splitB φ z) + (1 - t) * (splitA ψ z + r * splitB ψ z) := by
      funext z; rw [hθ_A, hθ_B]; ring
    have hchild_m :
        (fun z => splitA θ z - r * splitB θ z) =
        fun z => t * (splitA φ z - r * splitB φ z) + (1 - t) * (splitA ψ z - r * splitB ψ z) := by
      funext z; rw [hθ_A, hθ_B]; ring
    have hcp := recGain_convex hr
      (isBoundedTable_child hφ hr) (isBoundedTable_child hψ hr) ht0 ht1
    have hcm := recGain_convex hr
      (isBoundedTable_child hφ (by simpa [abs_neg] using hr : |-r| ≤ 1))
      (isBoundedTable_child hψ (by simpa [abs_neg] using hr : |-r| ≤ 1)) ht0 ht1
    have hcm' :
        recGain r (fun z => t * (splitA φ z - r * splitB φ z) +
          (1 - t) * (splitA ψ z - r * splitB ψ z)) ≤
        t * recGain r (fun z => splitA φ z - r * splitB φ z) +
        (1 - t) * recGain r (fun z => splitA ψ z - r * splitB ψ z) := by
      simpa [sub_eq_add_neg, neg_mul] using hcm
    rw [hchild_p, hchild_m]
    linarith

/-- Algebraic step inequality: for `|m ± d| ≤ 1`,
`stepJ m d ≤ 2 √(1 - m²) - (√(1 - (m + d)²) + √(1 - (m - d)²))`. -/
theorem stepJ_le_two_sqrt_diff {m d : ℝ} (hp : |m + d| ≤ 1) (hm : |m - d| ≤ 1) :
    stepJ m d ≤
      2 * Real.sqrt (1 - m ^ 2) -
        (Real.sqrt (1 - (m + d) ^ 2) + Real.sqrt (1 - (m - d) ^ 2)) := by
  have hmp := abs_le.mp hp
  have hmm := abs_le.mp hm
  have hm_abs : -1 ≤ m ∧ m ≤ 1 := by constructor <;> linarith
  have hV_nonneg : 0 ≤ 1 - m ^ 2 := by nlinarith
  have hV_le_one : 1 - m ^ 2 ≤ 1 := by nlinarith
  have hup_nonneg : 0 ≤ 1 - (m + d) ^ 2 := by nlinarith
  have hum_nonneg : 0 ≤ 1 - (m - d) ^ 2 := by nlinarith
  set V : ℝ := 1 - m ^ 2
  set u₁ : ℝ := Real.sqrt (1 - (m + d) ^ 2)
  set u₂ : ℝ := Real.sqrt (1 - (m - d) ^ 2)
  set p : ℝ := (u₁ + u₂) / 2
  set q : ℝ := (u₁ - u₂) / 2
  have hu₁_sq : u₁ ^ 2 = 1 - (m + d) ^ 2 := Real.sq_sqrt hup_nonneg
  have hu₂_sq : u₂ ^ 2 = 1 - (m - d) ^ 2 := Real.sq_sqrt hum_nonneg
  have hpq_sum : p ^ 2 + q ^ 2 = V - d ^ 2 := by
    have : p ^ 2 + q ^ 2 = (u₁ ^ 2 + u₂ ^ 2) / 2 := by dsimp [p, q]; ring
    rw [this, hu₁_sq, hu₂_sq]; dsimp [V]; ring
  have hpq_prod : p * q = -(m * d) := by
    have : p * q = (u₁ ^ 2 - u₂ ^ 2) / 4 := by dsimp [p, q]; ring
    rw [this, hu₁_sq, hu₂_sq]; ring
  have hp_nonneg : 0 ≤ p := by
    dsimp [p]; linarith [Real.sqrt_nonneg (1 - (m + d) ^ 2), Real.sqrt_nonneg (1 - (m - d) ^ 2)]
  have hp_sq_le_V : p ^ 2 ≤ V := by nlinarith [sq_nonneg q, sq_nonneg d]
  have hV_q_sq : V * q ^ 2 ≥ m ^ 2 * d ^ 2 := by
    have h1 : p ^ 2 * q ^ 2 = m ^ 2 * d ^ 2 := by
      calc p ^ 2 * q ^ 2 = (p * q) ^ 2 := by ring
        _ = (-(m * d)) ^ 2 := by rw [hpq_prod]
        _ = m ^ 2 * d ^ 2 := by ring
    nlinarith [sq_nonneg q]
  have hmain : d ^ 2 ≤ V * (V - p ^ 2) := by
    have : V * (V - p ^ 2) = V * q ^ 2 + V * d ^ 2 := by
      have : V - p ^ 2 = q ^ 2 + d ^ 2 := by linarith
      rw [this]; ring
    rw [this]
    have hVd : V * d ^ 2 = (1 - m ^ 2) * d ^ 2 := rfl
    nlinarith
  have hsqrtV_le_one : Real.sqrt V ≤ 1 := by
    calc Real.sqrt V ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hV_le_one
      _ = 1 := Real.sqrt_one
  have hp_le_sqrtV : p ≤ Real.sqrt V := by
    calc p = Real.sqrt (p ^ 2) := (Real.sqrt_sq hp_nonneg).symm
      _ ≤ Real.sqrt V := Real.sqrt_le_sqrt hp_sq_le_V
  have hV_sub_p_sq : V - p ^ 2 ≤ 2 * (Real.sqrt V - p) := by
    have hfac : V - p ^ 2 = (Real.sqrt V - p) * (Real.sqrt V + p) := by
      have hsq : (Real.sqrt V) ^ 2 = V := Real.sq_sqrt hV_nonneg
      calc V - p ^ 2 = (Real.sqrt V) ^ 2 - p ^ 2 := by rw [hsq]
        _ = (Real.sqrt V - p) * (Real.sqrt V + p) := by ring
    rw [hfac]
    have hsum_le2 : Real.sqrt V + p ≤ 2 := by linarith
    have hdiff_nn : 0 ≤ Real.sqrt V - p := by linarith
    calc (Real.sqrt V - p) * (Real.sqrt V + p)
        ≤ (Real.sqrt V - p) * 2 := mul_le_mul_of_nonneg_left hsum_le2 hdiff_nn
      _ = 2 * (Real.sqrt V - p) := by ring
  have h_end : 2 * (Real.sqrt V - p) = 2 * Real.sqrt V - (u₁ + u₂) := by
    dsimp [p]; ring
  rcases eq_or_lt_of_le hV_nonneg with hV0 | hVpos
  · have hm_sq : m ^ 2 = 1 := by linarith
    have hd0 : d = 0 := by
      have hsq1 : (m + d) ^ 2 ≤ 1 := by
        have := sq_le_sq.mpr (show |m + d| ≤ |(1 : ℝ)| by simpa using hp)
        linarith
      have hsq2 : (m - d) ^ 2 ≤ 1 := by
        have := sq_le_sq.mpr (show |m - d| ≤ |(1 : ℝ)| by simpa using hm)
        linarith
      have hsum : (m + d) ^ 2 + (m - d) ^ 2 = 2 * m ^ 2 + 2 * d ^ 2 := by ring
      have hd2 : d ^ 2 = 0 := by linarith [sq_nonneg d]
      exact sq_eq_zero_iff.mp hd2
    have hup0 : 1 - (m + d) ^ 2 = 0 := by rw [hd0]; linarith
    have hum0 : 1 - (m - d) ^ 2 = 0 := by rw [hd0]; linarith
    have hV0' : V = 0 := hV0.symm
    change stepJ m d ≤ 2 * Real.sqrt V - (u₁ + u₂)
    dsimp only [u₁, u₂]
    rw [hup0, hum0, hV0']
    simp [stepJ, hd0]
  · have hJ_le : stepJ m d ≤ V - p ^ 2 := by
      unfold stepJ
      change d ^ 2 / V ≤ V - p ^ 2
      rw [div_le_iff₀ hVpos]
      linarith
    linarith

/-- Nonnegativity of `stepJ` when `|m| ≤ 1`. -/
theorem stepJ_nonneg {m d : ℝ} (hm : |m| ≤ 1) : 0 ≤ stepJ m d := by
  unfold stepJ
  have h1 : 0 ≤ 1 - m ^ 2 := by
    have := abs_le.mp hm; nlinarith
  exact div_nonneg (sq_nonneg d) h1

/-- Nonnegativity of `recGain r φ` for any bounded table `φ` and `|r| ≤ 1`. -/
theorem recGain_nonneg {r : ℝ} (hr : |r| ≤ 1) :
    ∀ {n : ℕ} {φ : (Fin n → Bool) → ℝ}, IsBoundedTable φ → 0 ≤ recGain r φ
  | 0, _, _ => by simp [recGain]
  | _ + 1, φ, hφ => by
    simp only [recGain]
    have hJ : 0 ≤ stepJ (cubeAvg φ) (cubeAvg (splitB φ)) :=
      stepJ_nonneg (abs_cubeAvg_le_one hφ)
    have hp := recGain_nonneg hr (isBoundedTable_child hφ hr)
    have hm := recGain_nonneg hr (isBoundedTable_child hφ (by simpa [abs_neg] using hr : |-r| ≤ 1))
    have hm' : 0 ≤ recGain r (fun z => splitA φ z - r * splitB φ z) := by
      simpa [sub_eq_add_neg, neg_mul] using hm
    linarith

/-- Dimension-free variance bound: `recGain r φ ≤ 2 √(1 - (cubeAvg φ)²)` for all bounded tables
`φ` and `|r| ≤ 1`. -/
theorem recGain_le_two_sqrt_var {r : ℝ} (hr : |r| ≤ 1) :
    ∀ {n : ℕ} {φ : (Fin n → Bool) → ℝ},
      IsBoundedTable φ → recGain r φ ≤ 2 * Real.sqrt (1 - (cubeAvg φ) ^ 2)
  | 0, φ, _ => by
    simp only [recGain]
    positivity
  | _ + 1, φ, hφ => by
    simp only [recGain]
    let φ₁ : (Fin _ → Bool) → ℝ := fun z => φ (Fin.cons true z)
    let φ₂ : (Fin _ → Bool) → ℝ := fun z => φ (Fin.cons false z)
    have hφ₁ : IsBoundedTable φ₁ := fun z => hφ (Fin.cons true z)
    have hφ₂ : IsBoundedTable φ₂ := fun z => hφ (Fin.cons false z)
    have hr' := abs_le.mp hr
    have ht1 : 0 ≤ (1 + r) / 2 := by linarith
    have ht2 : (1 + r) / 2 ≤ 1 := by linarith
    have h1m : 1 - (1 + r) / 2 = (1 - r) / 2 := by ring
    have hcp_eq :
        (fun z => splitA φ z + r * splitB φ z) =
        fun z => ((1 + r) / 2) * φ₁ z + (1 - (1 + r) / 2) * φ₂ z := by
      funext z; simp only [splitA, splitB, φ₁, φ₂]; ring
    have hcm_eq :
        (fun z => splitA φ z - r * splitB φ z) =
        fun z => ((1 - r) / 2) * φ₁ z + (1 - (1 - r) / 2) * φ₂ z := by
      funext z; simp only [splitA, splitB, φ₁, φ₂]; ring
    have hconv_p := recGain_convex hr hφ₁ hφ₂ ht1 ht2
    have hconv_m := recGain_convex hr hφ₁ hφ₂ (by linarith : 0 ≤ (1 - r) / 2)
      (by linarith : (1 - r) / 2 ≤ 1)
    rw [← hcp_eq] at hconv_p
    rw [← hcm_eq] at hconv_m
    have havg_children :
        (recGain r (fun z => splitA φ z + r * splitB φ z) +
         recGain r (fun z => splitA φ z - r * splitB φ z)) / 2 ≤
        (recGain r φ₁ + recGain r φ₂) / 2 := by
      linarith
    have ih₁ := recGain_le_two_sqrt_var hr hφ₁
    have ih₂ := recGain_le_two_sqrt_var hr hφ₂
    have hm1 : cubeAvg φ₁ = cubeAvg φ + cubeAvg (splitB φ) := by
      rw [← cubeAvg_splitA, ← cubeAvg_add]
      congr 1; funext z; exact (splitA_add_splitB φ z).symm
    have hm2 : cubeAvg φ₂ = cubeAvg φ - cubeAvg (splitB φ) := by
      rw [← cubeAvg_splitA, ← cubeAvg_sub]
      congr 1; funext z; exact (splitA_sub_splitB φ z).symm
    rw [hm1] at ih₁
    rw [hm2] at ih₂
    have hstep := stepJ_le_two_sqrt_diff
      (abs_avg_add_splitB_le_one hφ) (abs_avg_sub_splitB_le_one hφ)
    linarith

theorem recGain_le_two {r : ℝ} (hr : |r| ≤ 1) {n : ℕ} {φ : (Fin n → Bool) → ℝ}
    (hφ : IsBoundedTable φ) :
    recGain r φ ≤ 2 := by
  have h1 := recGain_le_two_sqrt_var hr hφ
  have h2 : Real.sqrt (1 - (cubeAvg φ) ^ 2) ≤ 1 := by
    calc Real.sqrt (1 - (cubeAvg φ) ^ 2) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (cubeAvg φ)])
      _ = 1 := Real.sqrt_one
  linarith

/-! ### Section 2: Quadratic functional `recT` and denominator-control bound -/

theorem recT_nonneg (r : ℝ) : ∀ {n : ℕ} (φ : (Fin n → Bool) → ℝ), 0 ≤ recT r φ
  | 0, _ => by simp [recT]
  | _ + 1, φ => by
    simp only [recT]
    have hp := recT_nonneg r (fun z => splitA φ z + r * splitB φ z)
    have hm := recT_nonneg r (fun z => splitA φ z - r * splitB φ z)
    nlinarith [sq_nonneg (cubeAvg (splitB φ))]

theorem recT_smul (r : ℝ) :
    ∀ {n : ℕ} (c : ℝ) (φ : (Fin n → Bool) → ℝ),
      recT r (fun x => c * φ x) = c ^ 2 * recT r φ
  | 0, _, _ => by simp [recT]
  | _ + 1, c, φ => by
    simp only [recT]
    have hA : splitA (fun x => c * φ x) = fun z => c * splitA φ z := by
      funext z; simp only [splitA]; ring
    have hB : splitB (fun x => c * φ x) = fun z => c * splitB φ z := by
      funext z; simp only [splitB]; ring
    have hP : (fun z => splitA (fun x => c * φ x) z + r * splitB (fun x => c * φ x) z) =
        fun z => c * (splitA φ z + r * splitB φ z) := by
      funext z; rw [hA, hB]; ring
    have hM : (fun z => splitA (fun x => c * φ x) z - r * splitB (fun x => c * φ x) z) =
        fun z => c * (splitA φ z - r * splitB φ z) := by
      funext z; rw [hA, hB]; ring
    rw [hP, hM, hB, cubeAvg_mul_left, recT_smul, recT_smul]
    ring

theorem recT_parallelogram (r : ℝ) :
    ∀ {n : ℕ} (φ ψ : (Fin n → Bool) → ℝ),
      recT r (fun x => φ x + ψ x) + recT r (fun x => φ x - ψ x) =
        2 * recT r φ + 2 * recT r ψ
  | 0, _, _ => by simp [recT]
  | _ + 1, φ, ψ => by
    simp only [recT]
    have hAp : splitA (fun x => φ x + ψ x) = fun z => splitA φ z + splitA ψ z := by
      funext z; simp only [splitA]; ring
    have hAm : splitA (fun x => φ x - ψ x) = fun z => splitA φ z - splitA ψ z := by
      funext z; simp only [splitA]; ring
    have hBp : splitB (fun x => φ x + ψ x) = fun z => splitB φ z + splitB ψ z := by
      funext z; simp only [splitB]; ring
    have hBm : splitB (fun x => φ x - ψ x) = fun z => splitB φ z - splitB ψ z := by
      funext z; simp only [splitB]; ring
    have h1 : (fun z => splitA (fun x => φ x + ψ x) z + r * splitB (fun x => φ x + ψ x) z) =
        fun z => (splitA φ z + r * splitB φ z) + (splitA ψ z + r * splitB ψ z) := by
      funext z; rw [hAp, hBp]; ring
    have h2 : (fun z => splitA (fun x => φ x - ψ x) z + r * splitB (fun x => φ x - ψ x) z) =
        fun z => (splitA φ z + r * splitB φ z) - (splitA ψ z + r * splitB ψ z) := by
      funext z; rw [hAm, hBm]; ring
    have h3 : (fun z => splitA (fun x => φ x + ψ x) z - r * splitB (fun x => φ x + ψ x) z) =
        fun z => (splitA φ z - r * splitB φ z) + (splitA ψ z - r * splitB ψ z) := by
      funext z; rw [hAp, hBp]; ring
    have h4 : (fun z => splitA (fun x => φ x - ψ x) z - r * splitB (fun x => φ x - ψ x) z) =
        fun z => (splitA φ z - r * splitB φ z) - (splitA ψ z - r * splitB ψ z) := by
      funext z; rw [hAm, hBm]; ring
    rw [h1, h2, h3, h4, hBp, hBm, cubeAvg_add, cubeAvg_sub]
    have ihp := recT_parallelogram r (fun z => splitA φ z + r * splitB φ z)
      (fun z => splitA ψ z + r * splitB ψ z)
    have ihm := recT_parallelogram r (fun z => splitA φ z - r * splitB φ z)
      (fun z => splitA ψ z - r * splitB ψ z)
    linarith [sq_nonneg (cubeAvg (splitB φ)), sq_nonneg (cubeAvg (splitB ψ))]

theorem recT_split (r : ℝ) {n : ℕ} (φ : (Fin (n + 1) → Bool) → ℝ) :
    recT r φ = (cubeAvg (splitB φ)) ^ 2 + recT r (splitA φ) + r ^ 2 * recT r (splitB φ) := by
  simp only [recT]
  have hpar := recT_parallelogram r (splitA φ) (fun z => r * splitB φ z)
  have hsmul := recT_smul r r (splitB φ)
  linarith

theorem tableVar_nonneg {n : ℕ} (φ : (Fin n → Bool) → ℝ) : 0 ≤ tableVar φ := by
  unfold tableVar
  have h : 0 ≤ cubeAvg (fun x => (φ x - cubeAvg φ) ^ 2) :=
    cubeAvg_nonneg fun x => sq_nonneg _
  have hexp : cubeAvg (fun x => (φ x - cubeAvg φ) ^ 2) =
      cubeAvg (fun x => (φ x) ^ 2) - (cubeAvg φ) ^ 2 := by
    have hfun : (fun x => (φ x - cubeAvg φ) ^ 2) =
        fun x => (φ x) ^ 2 - 2 * cubeAvg φ * φ x + (cubeAvg φ) ^ 2 := by
      funext x; ring
    rw [hfun, cubeAvg_add, cubeAvg_sub, cubeAvg_mul_left, cubeAvg_const]
    ring
  linarith

theorem tableVar_succ {n : ℕ} (φ : (Fin (n + 1) → Bool) → ℝ) :
    tableVar φ = tableVar (splitA φ) + (cubeAvg (splitB φ)) ^ 2 + tableVar (splitB φ) := by
  unfold tableVar
  rw [cubeAvg_succ (fun x => (φ x) ^ 2), ← cubeAvg_splitA φ]
  have hsq :
      (cubeAvg (fun z => (φ (Fin.cons true z)) ^ 2) +
       cubeAvg (fun z => (φ (Fin.cons false z)) ^ 2)) / 2 =
      cubeAvg (fun z => (splitA φ z) ^ 2) + cubeAvg (fun z => (splitB φ z) ^ 2) := by
    have h1 : (cubeAvg (fun z => (φ (Fin.cons true z)) ^ 2) +
            cubeAvg (fun z => (φ (Fin.cons false z)) ^ 2)) / 2 =
        cubeAvg (fun z => ((φ (Fin.cons true z)) ^ 2 + (φ (Fin.cons false z)) ^ 2) / 2) := by
      simp_rw [div_eq_mul_inv]
      rw [cubeAvg_mul_right, cubeAvg_add]
    rw [h1, ← cubeAvg_add]
    congr 1; funext z; simp only [splitA, splitB]; ring
  rw [hsq]
  ring

theorem deg1Coeff_zero {n : ℕ} (φ : (Fin (n + 1) → Bool) → ℝ) :
    deg1Coeff φ 0 = cubeAvg (splitB φ) := by
  unfold deg1Coeff
  rw [cubeAvg_succ]
  simp only [Fin.cons_zero, bitSign, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
  have hneg : cubeAvg (fun z => -φ (Fin.cons false z)) = -cubeAvg (fun z => φ (Fin.cons false z)) := by
    have : (fun z => -φ (Fin.cons false z)) = fun z => (-1 : ℝ) * φ (Fin.cons false z) := by
      funext z; ring
    rw [this, cubeAvg_mul_left]; ring
  rw [hneg]
  unfold splitB
  simp_rw [div_eq_mul_inv]
  rw [cubeAvg_mul_right, cubeAvg_sub]
  ring

theorem deg1Coeff_succ {n : ℕ} (φ : (Fin (n + 1) → Bool) → ℝ) (i : Fin n) :
    deg1Coeff φ i.succ = deg1Coeff (splitA φ) i := by
  unfold deg1Coeff
  rw [cubeAvg_succ]
  simp only [Fin.cons_succ]
  unfold splitA
  have hfun : (fun z => (φ (Fin.cons true z) + φ (Fin.cons false z)) / 2 * bitSign (z i)) =
      fun z => (φ (Fin.cons true z) * bitSign (z i) +
                φ (Fin.cons false z) * bitSign (z i)) * (2 : ℝ)⁻¹ := by
    funext z; ring
  rw [hfun, cubeAvg_mul_right, cubeAvg_add]
  ring

theorem deg1Weight_succ {n : ℕ} (φ : (Fin (n + 1) → Bool) → ℝ) :
    deg1Weight φ = (cubeAvg (splitB φ)) ^ 2 + deg1Weight (splitA φ) := by
  unfold deg1Weight
  rw [Fin.sum_univ_succ, deg1Coeff_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [deg1Coeff_succ]

theorem deg1Weight_le_tableVar :
    ∀ {n : ℕ} (φ : (Fin n → Bool) → ℝ), deg1Weight φ ≤ tableVar φ
  | 0, φ => by
    unfold deg1Weight tableVar
    have h0 : 0 ≤ tableVar φ := tableVar_nonneg φ
    unfold tableVar at h0
    simpa using h0
  | _ + 1, φ => by
    rw [deg1Weight_succ, tableVar_succ]
    linarith [deg1Weight_le_tableVar (splitA φ), tableVar_nonneg (splitB φ)]

theorem recT_le_tableVar {r : ℝ} (hr : |r| ≤ 1) :
    ∀ {n : ℕ} (φ : (Fin n → Bool) → ℝ), recT r φ ≤ tableVar φ
  | 0, φ => by
    simp only [recT]
    exact tableVar_nonneg φ
  | _ + 1, φ => by
    rw [recT_split, tableVar_succ]
    have hr2 : r ^ 2 ≤ 1 := by
      have := abs_le.mp hr; nlinarith
    have ihA := recT_le_tableVar hr (splitA φ)
    have ihB := recT_le_tableVar hr (splitB φ)
    have hT0 := recT_nonneg r (splitB φ)
    nlinarith

theorem recT_le_deg1_add_sq_rem {r : ℝ} (hr : |r| ≤ 1) :
    ∀ {n : ℕ} (φ : (Fin n → Bool) → ℝ),
      recT r φ ≤ deg1Weight φ + r ^ 2 * (tableVar φ - deg1Weight φ)
  | 0, φ => by
    simp only [recT, deg1Weight, Finset.univ_eq_empty, Finset.sum_empty, zero_add, sub_zero]
    exact mul_nonneg (sq_nonneg r) (tableVar_nonneg φ)
  | _ + 1, φ => by
    rw [recT_split, deg1Weight_succ, tableVar_succ]
    have ihA := recT_le_deg1_add_sq_rem hr (splitA φ)
    have hTB := recT_le_tableVar hr (splitB φ)
    nlinarith [sq_nonneg r]

/-- Inductive denominator-control bound on every subtree `φ`. -/
theorem recGain_le_denom_control {r μ t : ℝ} (hr : |r| ≤ 1)
    (hμ : |μ| ≤ 1) (ht0 : 0 < t) (hK : 0 < 1 - μ ^ 2 - 2 * t) :
    ∀ {n : ℕ} {φ : (Fin n → Bool) → ℝ},
      IsBoundedTable φ →
      recGain r φ ≤
        recT r φ / (1 - μ ^ 2 - 2 * t) +
        2 * ((cubeAvg φ - μ) ^ 2 + r ^ 2 * recT r φ) / t ^ 2
  | 0, φ, _ => by
    simp only [recGain, recT, zero_div, mul_zero, add_zero, zero_add]
    positivity
  | _ + 1, φ, hφ => by
    set K : ℝ := 1 - μ ^ 2 - 2 * t
    by_cases hfar : t ≤ |cubeAvg φ - μ|
    · have h1 : 1 ≤ (cubeAvg φ - μ) ^ 2 / t ^ 2 := by
        rw [one_le_div (sq_pos_of_pos ht0)]
        have : t ^ 2 ≤ |cubeAvg φ - μ| ^ 2 := by nlinarith
        simpa [sq_abs] using this
      have h2 : 2 ≤ 2 * ((cubeAvg φ - μ) ^ 2 + r ^ 2 * recT r φ) / t ^ 2 := by
        have hT0 : 0 ≤ r ^ 2 * recT r φ := mul_nonneg (sq_nonneg r) (recT_nonneg r φ)
        have h3 : (cubeAvg φ - μ) ^ 2 / t ^ 2 ≤
            ((cubeAvg φ - μ) ^ 2 + r ^ 2 * recT r φ) / t ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
        have h4 : 2 * ((cubeAvg φ - μ) ^ 2 + r ^ 2 * recT r φ) / t ^ 2 =
            2 * (((cubeAvg φ - μ) ^ 2 + r ^ 2 * recT r φ) / t ^ 2) := by ring
        linarith
      have hTdiv : 0 ≤ recT r φ / K := div_nonneg (recT_nonneg r φ) (le_of_lt hK)
      linarith [recGain_le_two hr hφ]
    · push Not at hfar
      have hm_abs : |cubeAvg φ| ≤ 1 := abs_cubeAvg_le_one hφ
      have hm_sum : |cubeAvg φ + μ| ≤ 2 := by
        calc |cubeAvg φ + μ| ≤ |cubeAvg φ| + |μ| := abs_add_le _ _
          _ ≤ 1 + 1 := by linarith
          _ = 2 := by norm_num
      have hdenom : K ≤ 1 - (cubeAvg φ) ^ 2 := by
        have hprod : |(cubeAvg φ - μ) * (cubeAvg φ + μ)| ≤ 2 * t := by
          rw [abs_mul]
          nlinarith [abs_nonneg (cubeAvg φ - μ), abs_nonneg (cubeAvg φ + μ)]
        have hdiff : (cubeAvg φ) ^ 2 - μ ^ 2 = (cubeAvg φ - μ) * (cubeAvg φ + μ) := by ring
        have := (abs_le.mp hprod).2
        dsimp [K]
        linarith
      have hJ : stepJ (cubeAvg φ) (cubeAvg (splitB φ)) ≤ (cubeAvg (splitB φ)) ^ 2 / K := by
        unfold stepJ
        exact div_le_div_of_nonneg_left (sq_nonneg _) hK hdenom
      let φp : (Fin _ → Bool) → ℝ := fun z => splitA φ z + r * splitB φ z
      let φm : (Fin _ → Bool) → ℝ := fun z => splitA φ z - r * splitB φ z
      have hφp : IsBoundedTable φp := isBoundedTable_child hφ hr
      have hφm : IsBoundedTable φm := by
        have := isBoundedTable_child hφ (by simpa [abs_neg] using hr : |-r| ≤ 1)
        simpa [φm, sub_eq_add_neg, neg_mul] using this
      have ihp := recGain_le_denom_control hr hμ ht0 hK hφp
      have ihm := recGain_le_denom_control hr hμ ht0 hK hφm
      have hmp_avg : cubeAvg φp = cubeAvg φ + r * cubeAvg (splitB φ) := by
        simp only [φp, cubeAvg_add, cubeAvg_mul_left, cubeAvg_splitA]
      have hmm_avg : cubeAvg φm = cubeAvg φ - r * cubeAvg (splitB φ) := by
        simp only [φm, cubeAvg_sub, cubeAvg_mul_left, cubeAvg_splitA]
      rw [hmp_avg] at ihp
      rw [hmm_avg] at ihm
      simp only [recGain, recT]
      change stepJ (cubeAvg φ) (cubeAvg (splitB φ)) + (recGain r φp + recGain r φm) / 2 ≤
        ((cubeAvg (splitB φ)) ^ 2 + (recT r φp + recT r φm) / 2) / K +
        2 * ((cubeAvg φ - μ) ^ 2 +
          r ^ 2 * ((cubeAvg (splitB φ)) ^ 2 + (recT r φp + recT r φm) / 2)) / t ^ 2
      have halg :
          ((cubeAvg (splitB φ)) ^ 2 / K +
            ((recT r φp / K + 2 * ((cubeAvg φ + r * cubeAvg (splitB φ) - μ) ^ 2 +
              r ^ 2 * recT r φp) / t ^ 2) +
             (recT r φm / K + 2 * ((cubeAvg φ - r * cubeAvg (splitB φ) - μ) ^ 2 +
              r ^ 2 * recT r φm) / t ^ 2)) / 2) =
          ((cubeAvg (splitB φ)) ^ 2 + (recT r φp + recT r φm) / 2) / K +
          2 * ((cubeAvg φ - μ) ^ 2 +
            r ^ 2 * ((cubeAvg (splitB φ)) ^ 2 + (recT r φp + recT r φm) / 2)) / t ^ 2 := by
        ring
      linarith

end WeinbergerShayevitzQuadraticLoss
