/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import WeinbergerShayevitzQuadraticLoss.RecursionBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative High-Noise Concentration onto a Signed Dictator

Elementary inductive moment bounds for degree-1 linear forms `L(x) = ∑_i a_i Z_i` (`Z_i = 2 X_i - 1 = bitSign (x i)`):
- `E[L] = 0`, `E[L²] = W`, `E[L³] = 0`, exact `E[L⁴] = 3 W² - 2 ∑_i a_i⁴`, `E[L⁶] ≤ 15 W³`;
- Pointwise `(u + 2)⁶ ≤ 32 (u⁶ + 64)` for `u ≥ 0` and Cauchy–Schwarz `E[(A² - 1)²] ≤ 51 √D`;
- Exact identity `E[(A² - 1)²] = D² + 4 μ² W + 2 (W² - ∑_i a_i⁴) ≥ 2 W (1 - D - max_i a_i²)`;
- Quantitative signed-dictator disagreement bound `ε ≤ (D + 51 √D / (2 W)) / 2` whenever `W > 0`.
-/

@[expose] public section

namespace WeinbergerShayevitzQuadraticLoss

open scoped BigOperators

/-- Linear form `L_a(x) = ∑_i a_i Z_i` (`Z_i = 2 X_i - 1 = bitSign (x i)`) on the Boolean cube. -/
noncomputable def linForm {n : ℕ} (a : Fin n → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => ∑ i : Fin n, a i * bitSign (x i)

theorem cubeAvg_sq_mul_le {n : ℕ} (u v : (Fin n → Bool) → ℝ) :
    (cubeAvg (fun x => u x * v x)) ^ 2 ≤
      cubeAvg (fun x => (u x) ^ 2) * cubeAvg (fun x => (v x) ^ 2) := by
  unfold cubeAvg
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool)) u v
  have h2 : (0 : ℝ) ≤ (1 / (2 : ℝ) ^ n) ^ 2 := by positivity
  calc
    ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, u x * v x) ^ 2
        = (1 / (2 : ℝ) ^ n) ^ 2 * (∑ x : Fin n → Bool, u x * v x) ^ 2 := by ring
    _ ≤ (1 / (2 : ℝ) ^ n) ^ 2 *
          ((∑ x : Fin n → Bool, (u x) ^ 2) * (∑ x : Fin n → Bool, (v x) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs h2
    _ = ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, (u x) ^ 2) *
          ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, (v x) ^ 2) := by ring

theorem linForm_succ {n : ℕ} (a : Fin (n + 1) → ℝ) (b : Bool) (z : Fin n → Bool) :
    linForm a (Fin.cons b z) = a 0 * bitSign b + linForm (fun i => a i.succ) z := by
  unfold linForm
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem cubeAvg_linForm_eq_zero :
    ∀ {n : ℕ} (a : Fin n → ℝ), cubeAvg (linForm a) = 0
  | 0, a => by
    have h0 : linForm a = fun _ => (0 : ℝ) := by funext x; simp [linForm]
    rw [h0, cubeAvg_zero]
  | _ + 1, a => by
    rw [cubeAvg_succ]
    simp only [linForm_succ, bitSign, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
    rw [cubeAvg_add, cubeAvg_add, cubeAvg_const, cubeAvg_const, cubeAvg_linForm_eq_zero]
    ring

theorem cubeAvg_linForm_sq :
    ∀ {n : ℕ} (a : Fin n → ℝ),
      cubeAvg (fun x => (linForm a x) ^ 2) = ∑ i : Fin n, (a i) ^ 2
  | 0, a => by
    have h0 : (fun x : Fin 0 → Bool => (linForm a x) ^ 2) = fun _ => (0 : ℝ) := by
      funext x; simp [linForm]
    rw [h0, cubeAvg_zero]; simp
  | _ + 1, a => by
    rw [cubeAvg_succ, Fin.sum_univ_succ]
    simp only [linForm_succ, bitSign, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
    have havg :
        (cubeAvg (fun z => (a 0 + linForm (fun i => a i.succ) z) ^ 2) +
         cubeAvg (fun z => (-a 0 + linForm (fun i => a i.succ) z) ^ 2)) / 2 =
        cubeAvg (fun z => (a 0) ^ 2 + (linForm (fun i => a i.succ) z) ^ 2) := by
      have hsum :
          cubeAvg (fun z => (a 0 + linForm (fun i => a i.succ) z) ^ 2) +
          cubeAvg (fun z => (-a 0 + linForm (fun i => a i.succ) z) ^ 2) =
          cubeAvg (fun z => 2 * ((a 0) ^ 2 + (linForm (fun i => a i.succ) z) ^ 2)) := by
        rw [← cubeAvg_add]
        congr 1; funext z; ring
      rw [hsum, cubeAvg_mul_left]; ring
    rw [havg, cubeAvg_add, cubeAvg_const, cubeAvg_linForm_sq]

theorem cubeAvg_linForm_cube :
    ∀ {n : ℕ} (a : Fin n → ℝ), cubeAvg (fun x => (linForm a x) ^ 3) = 0
  | 0, a => by
    have h0 : (fun x : Fin 0 → Bool => (linForm a x) ^ 3) = fun _ => (0 : ℝ) := by
      funext x; simp [linForm]
    rw [h0, cubeAvg_zero]
  | _ + 1, a => by
    rw [cubeAvg_succ]
    simp only [linForm_succ, bitSign, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
    have hsum :
        cubeAvg (fun z => (a 0 + linForm (fun i => a i.succ) z) ^ 3) +
        cubeAvg (fun z => (-a 0 + linForm (fun i => a i.succ) z) ^ 3) =
        cubeAvg (fun z => 6 * (a 0) ^ 2 * linForm (fun i => a i.succ) z +
          2 * (linForm (fun i => a i.succ) z) ^ 3) := by
      rw [← cubeAvg_add]
      congr 1; funext z; ring
    rw [hsum, cubeAvg_add, cubeAvg_mul_left, cubeAvg_mul_left,
      cubeAvg_linForm_eq_zero, cubeAvg_linForm_cube]
    ring

theorem cubeAvg_linForm_pow_four :
    ∀ {n : ℕ} (a : Fin n → ℝ),
      cubeAvg (fun x => (linForm a x) ^ 4) =
        3 * (∑ i : Fin n, (a i) ^ 2) ^ 2 - 2 * ∑ i : Fin n, (a i) ^ 4
  | 0, a => by
    have h0 : (fun x : Fin 0 → Bool => (linForm a x) ^ 4) = fun _ => (0 : ℝ) := by
      funext x; simp [linForm]
    rw [h0, cubeAvg_zero]; simp
  | _ + 1, a => by
    rw [cubeAvg_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [linForm_succ, bitSign, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
    set a' : Fin _ → ℝ := fun i => a i.succ
    have hsum :
        cubeAvg (fun z => (a 0 + linForm a' z) ^ 4) +
        cubeAvg (fun z => (-a 0 + linForm a' z) ^ 4) =
        cubeAvg (fun z =>
          2 * (a 0) ^ 4 + 12 * (a 0) ^ 2 * (linForm a' z) ^ 2 + 2 * (linForm a' z) ^ 4) := by
      rw [← cubeAvg_add]
      congr 1; funext z; ring
    rw [hsum, cubeAvg_add, cubeAvg_add, cubeAvg_const, cubeAvg_mul_left, cubeAvg_mul_left,
      cubeAvg_linForm_sq, cubeAvg_linForm_pow_four]
    ring

theorem cubeAvg_linForm_pow_four_le {n : ℕ} (a : Fin n → ℝ) :
    cubeAvg (fun x => (linForm a x) ^ 4) ≤ 3 * (∑ i : Fin n, (a i) ^ 2) ^ 2 := by
  rw [cubeAvg_linForm_pow_four]
  have h4 : 0 ≤ ∑ i : Fin n, (a i) ^ 4 := Finset.sum_nonneg fun i _ => by positivity
  linarith

theorem cubeAvg_linForm_pow_six_le :
    ∀ {n : ℕ} (a : Fin n → ℝ),
      cubeAvg (fun x => (linForm a x) ^ 6) ≤ 15 * (∑ i : Fin n, (a i) ^ 2) ^ 3
  | 0, a => by
    have h0 : (fun x : Fin 0 → Bool => (linForm a x) ^ 6) = fun _ => (0 : ℝ) := by
      funext x; simp [linForm]
    rw [h0, cubeAvg_zero]; simp
  | _ + 1, a => by
    rw [cubeAvg_succ, Fin.sum_univ_succ]
    simp only [linForm_succ, bitSign, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
    set a' : Fin _ → ℝ := fun i => a i.succ
    set W' : ℝ := ∑ i, (a' i) ^ 2
    have hW' : 0 ≤ W' := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hsum :
        cubeAvg (fun z => (a 0 + linForm a' z) ^ 6) +
        cubeAvg (fun z => (-a 0 + linForm a' z) ^ 6) =
        cubeAvg (fun z =>
          2 * (a 0) ^ 6 + 30 * (a 0) ^ 4 * (linForm a' z) ^ 2 +
          30 * (a 0) ^ 2 * (linForm a' z) ^ 4 + 2 * (linForm a' z) ^ 6) := by
      rw [← cubeAvg_add]
      congr 1; funext z; ring
    rw [hsum, cubeAvg_add, cubeAvg_add, cubeAvg_add, cubeAvg_const,
      cubeAvg_mul_left, cubeAvg_mul_left, cubeAvg_mul_left,
      cubeAvg_linForm_sq]
    have h4 := cubeAvg_linForm_pow_four_le a'
    have h6 := cubeAvg_linForm_pow_six_le a'
    have hc2 : 0 ≤ (a 0) ^ 2 := sq_nonneg (a 0)
    have hc4 : 0 ≤ (a 0) ^ 4 := by positivity
    have hc6 : 0 ≤ (a 0) ^ 6 := by positivity
    nlinarith

theorem add_two_pow_six_le (u : ℝ) (hu : 0 ≤ u) :
    (u + 2) ^ 6 ≤ 32 * (u ^ 6 + 64) := by
  have hfac : 32 * (u ^ 6 + 64) - (u + 2) ^ 6 =
      (u - 2) ^ 2 * (31 * u ^ 4 + 112 * u ^ 3 + 264 * u ^ 2 + 448 * u + 496) := by
    ring
  have hpoly : 0 ≤ 31 * u ^ 4 + 112 * u ^ 3 + 264 * u ^ 2 + 448 * u + 496 := by positivity
  have hprod : 0 ≤ (u - 2) ^ 2 * (31 * u ^ 4 + 112 * u ^ 3 + 264 * u ^ 2 + 448 * u + 496) :=
    mul_nonneg (sq_nonneg _) hpoly
  linarith

theorem boolVar_eq_tableVar {n : ℕ} (f : (Fin n → Bool) → Bool) :
    boolVar f = tableVar (boolToSign f) := by
  unfold boolVar tableVar
  have hsq : cubeAvg (fun x => (boolToSign f x) ^ 2) = 1 := by
    have : (fun x => (boolToSign f x) ^ 2) = fun _ => (1 : ℝ) := by
      funext x; simp [boolToSign, bitSign_sq]
    rw [this, cubeAvg_const]
  rw [hsq]

theorem highDegWeight_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) :
    0 ≤ highDegWeight f := by
  unfold highDegWeight
  have h := deg1Weight_le_tableVar (boolToSign f)
  rw [← boolVar_eq_tableVar f] at h
  linarith

theorem deg1Weight_le_one {n : ℕ} (f : (Fin n → Bool) → Bool) :
    deg1Weight (boolToSign f) ≤ 1 := by
  have h1 : deg1Weight (boolToSign f) ≤ boolVar f := by
    have hD := highDegWeight_nonneg f
    unfold highDegWeight at hD
    linarith
  have h2 : boolVar f ≤ 1 := by
    unfold boolVar; linarith [sq_nonneg (cubeAvg (boolToSign f))]
  linarith

theorem cubeAvg_approx_sub_sq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    cubeAvg (fun x => (cubeAvg (boolToSign f) + linForm (deg1Coeff (boolToSign f)) x -
      boolToSign f x) ^ 2) = highDegWeight f := by
  set F := boolToSign f
  set μ := cubeAvg F
  set a := deg1Coeff F
  set L := linForm a
  have hF2 : cubeAvg (fun x => (F x) ^ 2) = 1 := by
    have : (fun x => (F x) ^ 2) = fun _ => (1 : ℝ) := by
      funext x; simp [F, boolToSign, bitSign_sq]
    rw [this, cubeAvg_const]
  have hLF : cubeAvg (fun x => L x * F x) = deg1Weight F := by
    unfold deg1Weight
    have hfun : (fun x => L x * F x) = fun x => ∑ i : Fin n, a i * (F x * bitSign (x i)) := by
      funext x; simp only [L, linForm, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hfun]
    unfold cubeAvg
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
    have hi : a i = (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, F x * bitSign (x i) := rfl
    calc
      (1 / (2 : ℝ) ^ n) * (a i * ∑ x : Fin n → Bool, F x * bitSign (x i))
          = a i * ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, F x * bitSign (x i)) := by ring
      _ = a i * a i := by rw [← hi]
      _ = (deg1Coeff F i) ^ 2 := by ring
  have hexp :
      (fun x => (μ + L x - F x) ^ 2) =
      fun x => (μ ^ 2 + (L x) ^ 2 + (F x) ^ 2) + (2 * μ * L x - 2 * μ * F x - 2 * (L x * F x)) := by
    funext x; ring
  rw [hexp, cubeAvg_add, cubeAvg_add, cubeAvg_add, cubeAvg_sub, cubeAvg_sub,
    cubeAvg_const, cubeAvg_linForm_sq, hF2, cubeAvg_mul_left, cubeAvg_mul_left,
    cubeAvg_mul_left, cubeAvg_linForm_eq_zero, hLF]
  change (μ ^ 2 + deg1Weight F + 1) + (2 * μ * 0 - 2 * μ * μ - 2 * deg1Weight F) =
    highDegWeight f
  unfold highDegWeight boolVar
  change (μ ^ 2 + deg1Weight F + 1) + (2 * μ * 0 - 2 * μ * μ - 2 * deg1Weight F) =
    (1 - μ ^ 2) - deg1Weight F
  ring

theorem cubeAvg_B_sq_exact {n : ℕ} (f : (Fin n → Bool) → Bool) :
    let F := boolToSign f
    let μ := cubeAvg F
    let a := deg1Coeff F
    let W := deg1Weight F
    let D := highDegWeight f
    cubeAvg (fun x => ((μ + linForm a x) ^ 2 - 1) ^ 2) =
      D ^ 2 + 4 * μ ^ 2 * W + 2 * (W ^ 2 - ∑ i : Fin n, (a i) ^ 4) := by
  intro F μ a W D
  set L := linForm a
  have hB : (fun x => ((μ + L x) ^ 2 - 1) ^ 2) =
      fun x =>
        (D ^ 2 + 4 * μ ^ 2 * (L x) ^ 2 + ((L x) ^ 2 - W) ^ 2) +
        ((-4 * D * μ) * L x - (2 * D) * ((L x) ^ 2 - W) + (4 * μ) * (L x) ^ 3 -
          (4 * μ * W) * L x) := by
    funext x
    have hD : D = 1 - μ ^ 2 - W := rfl
    rw [hD]; ring
  rw [hB, cubeAvg_add, cubeAvg_add, cubeAvg_add, cubeAvg_sub, cubeAvg_add, cubeAvg_sub,
    cubeAvg_const, cubeAvg_mul_left, cubeAvg_mul_left, cubeAvg_mul_left,
    cubeAvg_mul_left, cubeAvg_mul_left]
  have hL1 : cubeAvg L = 0 := cubeAvg_linForm_eq_zero a
  have hL2 : cubeAvg (fun x => (L x) ^ 2) = W := cubeAvg_linForm_sq a
  have hL3 : cubeAvg (fun x => (L x) ^ 3) = 0 := cubeAvg_linForm_cube a
  have hL4 : cubeAvg (fun x => (L x) ^ 4) = 3 * W ^ 2 - 2 * ∑ i : Fin n, (a i) ^ 4 :=
    cubeAvg_linForm_pow_four a
  have hL2sub : cubeAvg (fun x => (L x) ^ 2 - W) = 0 := by
    rw [cubeAvg_sub, hL2, cubeAvg_const]; ring
  have hL2sub_sq : cubeAvg (fun x => ((L x) ^ 2 - W) ^ 2) =
      2 * (W ^ 2 - ∑ i : Fin n, (a i) ^ 4) := by
    have hfun : (fun x => ((L x) ^ 2 - W) ^ 2) =
        fun x => (L x) ^ 4 - 2 * W * (L x) ^ 2 + W ^ 2 := by
      funext x; ring
    rw [hfun, cubeAvg_add, cubeAvg_sub, cubeAvg_mul_left, cubeAvg_const, hL4, hL2]
    ring
  rw [hL1, hL2, hL3, hL2sub, hL2sub_sq]
  ring

theorem cubeAvg_B_sq_le_51_sqrt_D {n : ℕ} (f : (Fin n → Bool) → Bool) :
    let F := boolToSign f
    let μ := cubeAvg F
    let a := deg1Coeff F
    cubeAvg (fun x => ((μ + linForm a x) ^ 2 - 1) ^ 2) ≤ 51 * Real.sqrt (highDegWeight f) := by
  intro F μ a
  set L := linForm a
  set A : (Fin n → Bool) → ℝ := fun x => μ + L x
  set B : (Fin n → Bool) → ℝ := fun x => (A x) ^ 2 - 1
  have hμ_abs : |μ| ≤ 1 := abs_cubeAvg_le_one (isBoundedTable_boolToSign f)
  have hB_fac : ∀ x, (B x) ^ 2 = (A x - F x) * (B x * (A x + F x)) := by
    intro x
    have hF2 : (F x) ^ 2 = 1 := bitSign_sq (f x)
    dsimp [B]; nlinarith
  have hcs : (cubeAvg (fun x => (B x) ^ 2)) ^ 2 ≤
      cubeAvg (fun x => (A x - F x) ^ 2) * cubeAvg (fun x => (B x * (A x + F x)) ^ 2) := by
    have heq : (fun x => (B x) ^ 2) = fun x => (A x - F x) * (B x * (A x + F x)) :=
      funext hB_fac
    rw [heq]
    exact cubeAvg_sq_mul_le (fun x => A x - F x) (fun x => B x * (A x + F x))
  have hpt : ∀ x, (B x * (A x + F x)) ^ 2 ≤ 32 * ((L x) ^ 6 + 64) := by
    intro x
    have hF_abs : |F x| = 1 := bitSign_abs (f x)
    have hA_abs : |A x| ≤ |L x| + 1 := by
      dsimp [A]
      calc |μ + L x| ≤ |μ| + |L x| := abs_add_le _ _
        _ ≤ 1 + |L x| := by linarith
        _ = |L x| + 1 := by ring
    have hAF_abs : |A x + F x| ≤ |L x| + 2 := by
      calc |A x + F x| ≤ |A x| + |F x| := abs_add_le _ _
        _ ≤ (|L x| + 1) + 1 := by linarith
        _ = |L x| + 2 := by ring
    have hB_abs : |B x| ≤ (|L x| + 2) ^ 2 := by
      dsimp [B]
      have hAsq : (A x) ^ 2 ≤ (|L x| + 1) ^ 2 := by
        have hA_b := abs_le.mp hA_abs
        nlinarith [abs_nonneg (L x)]
      have h1 : |(A x) ^ 2 - 1| ≤ (A x) ^ 2 + 1 := by
        calc |(A x) ^ 2 - 1| ≤ |(A x) ^ 2| + |(1 : ℝ)| := abs_sub _ _
          _ = (A x) ^ 2 + 1 := by rw [abs_of_nonneg (sq_nonneg _), abs_one]
      nlinarith [abs_nonneg (L x)]
    have hprod_abs : |B x * (A x + F x)| ≤ (|L x| + 2) ^ 3 := by
      rw [abs_mul]
      calc |B x| * |A x + F x| ≤ (|L x| + 2) ^ 2 * (|L x| + 2) :=
            mul_le_mul hB_abs hAF_abs (abs_nonneg _) (by positivity)
        _ = (|L x| + 2) ^ 3 := by ring
    have hsq : (B x * (A x + F x)) ^ 2 ≤ (|L x| + 2) ^ 6 := by
      have h0 : 0 ≤ (|L x| + 2) ^ 3 := by positivity
      have := sq_le_sq.mpr (show |B x * (A x + F x)| ≤ |(|L x| + 2) ^ 3| by
        rw [abs_of_nonneg h0]; exact hprod_abs)
      calc (B x * (A x + F x)) ^ 2 ≤ ((|L x| + 2) ^ 3) ^ 2 := this
        _ = (|L x| + 2) ^ 6 := by ring
    have h6 := add_two_pow_six_le |L x| (abs_nonneg (L x))
    have hL6 : |L x| ^ 6 = (L x) ^ 6 := by
      have : (|L x| ^ 2) ^ 3 = ((L x) ^ 2) ^ 3 := by rw [sq_abs]
      linarith
    rw [hL6] at h6
    linarith
  have hM6 : cubeAvg (fun x => (B x * (A x + F x)) ^ 2) ≤ 51 ^ 2 := by
    have h1 : cubeAvg (fun x => (B x * (A x + F x)) ^ 2) ≤
        cubeAvg (fun x => 32 * ((L x) ^ 6 + 64)) := cubeAvg_mono hpt
    rw [cubeAvg_mul_left, cubeAvg_add, cubeAvg_const] at h1
    have hL6_le : cubeAvg (fun x => (L x) ^ 6) ≤ 15 := by
      have hW1 : deg1Weight F ≤ 1 := deg1Weight_le_one f
      have hW0 : 0 ≤ deg1Weight F := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hW2 : (deg1Weight F) ^ 2 ≤ 1 := by nlinarith
      have hpow : (deg1Weight F) ^ 3 ≤ 1 := by nlinarith
      calc cubeAvg (fun x => (L x) ^ 6) ≤ 15 * (deg1Weight F) ^ 3 := cubeAvg_linForm_pow_six_le a
        _ ≤ 15 * 1 := by linarith
        _ = 15 := by ring
    linarith
  have hD_eq : cubeAvg (fun x => (A x - F x) ^ 2) = highDegWeight f :=
    cubeAvg_approx_sub_sq f
  have hD0 : 0 ≤ highDegWeight f := highDegWeight_nonneg f
  have hB2_nonneg : 0 ≤ cubeAvg (fun x => (B x) ^ 2) := cubeAvg_nonneg fun x => sq_nonneg _
  have hsq_le : (cubeAvg (fun x => (B x) ^ 2)) ^ 2 ≤ (51 * Real.sqrt (highDegWeight f)) ^ 2 := by
    have hsq_rhs : (51 * Real.sqrt (highDegWeight f)) ^ 2 = 51 ^ 2 * highDegWeight f := by
      rw [mul_pow, Real.sq_sqrt hD0]
    rw [hsq_rhs]
    rw [hD_eq] at hcs
    nlinarith [cubeAvg_nonneg (fun x => sq_nonneg (B x * (A x + F x)))]
  have hrhs_nonneg : 0 ≤ 51 * Real.sqrt (highDegWeight f) := by positivity
  nlinarith

theorem disagreementProb_signedDictator {n : ℕ} (f : (Fin n → Bool) → Bool)
    (σ : Bool) (j : Fin n) :
    disagreementProb f (signedDictator σ j) =
      (1 - bitSign σ * deg1Coeff (boolToSign f) j) / 2 := by
  unfold disagreementProb deg1Coeff boolToSign signedDictator
  have hfun :
      (fun x : Fin n → Bool => if f x ≠ (if σ then x j else !(x j)) then (1 : ℝ) else 0) =
      fun x => (1 - bitSign σ * (bitSign (f x) * bitSign (x j))) / 2 := by
    funext x
    cases σ <;> cases hfx : f x <;> cases hxj : x j <;> simp [bitSign]
  rw [hfun]
  simp_rw [div_eq_mul_inv]
  rw [cubeAvg_mul_right, cubeAvg_sub, cubeAvg_const, cubeAvg_mul_left]

/-- C06: Quantitative high-noise concentration onto a signed dictator whenever `W > 0`. -/
theorem dictator_disagreement_bound
    {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hW : 0 < deg1Weight (boolToSign f)) :
    ∃ (σ : Bool) (j : Fin n),
      disagreementProb f (signedDictator σ j) ≤
        (highDegWeight f +
          51 * Real.sqrt (highDegWeight f) / (2 * deg1Weight (boolToSign f))) / 2 := by
  set F := boolToSign f
  set μ := cubeAvg F
  set a := deg1Coeff F
  set W := deg1Weight F
  set D := highDegWeight f
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : W = 0 := by
      change ∑ i : Fin n, (a i) ^ 2 = 0
      rw [h, Finset.sum_empty]
    linarith
  obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => (a i) ^ 2) hne
  set bstar : ℝ := (a j) ^ 2
  have hsum4 : ∑ i : Fin n, (a i) ^ 4 ≤ bstar * W := by
    calc
      ∑ i : Fin n, (a i) ^ 4
          = ∑ i : Fin n, (a i) ^ 2 * (a i) ^ 2 := by
              apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ ∑ i : Fin n, bstar * (a i) ^ 2 := by
              apply Finset.sum_le_sum; intro i _
              exact mul_le_mul_of_nonneg_right (hj_max i (Finset.mem_univ i)) (sq_nonneg _)
      _ = bstar * W := by rw [← Finset.mul_sum]; rfl
  have hlower : 2 * W * (1 - D - bstar) ≤ cubeAvg (fun x => ((μ + linForm a x) ^ 2 - 1) ^ 2) := by
    rw [cubeAvg_B_sq_exact f]
    have hDdef : μ ^ 2 + W = 1 - D := by
      change μ ^ 2 + W = 1 - ((1 - μ ^ 2) - W); ring
    nlinarith [sq_nonneg D, sq_nonneg μ]
  have hupper := cubeAvg_B_sq_le_51_sqrt_D f
  have h1mb : 1 - bstar ≤ D + 51 * Real.sqrt D / (2 * W) := by
    have h2W : 0 < 2 * W := by linarith
    have hmul : (2 * W) * (1 - D - bstar) ≤ 51 * Real.sqrt D := by linarith
    have hdiv : 1 - D - bstar ≤ 51 * Real.sqrt D / (2 * W) := by
      rw [le_div_iff₀ h2W]; linarith
    linarith
  have ha_le1 : |a j| ≤ 1 := by
    have h1 : (a j) ^ 2 ≤ W := by
      change (a j) ^ 2 ≤ ∑ i : Fin n, (a i) ^ 2
      exact Finset.single_le_sum (fun i _ => sq_nonneg (a i)) (Finset.mem_univ j)
    have h2 : (a j) ^ 2 ≤ 1 := le_trans h1 (deg1Weight_le_one f)
    have h3 : |a j| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using h2
    nlinarith [abs_nonneg (a j)]
  have hb_le_abs : bstar ≤ |a j| := by
    dsimp [bstar]
    have : (a j) ^ 2 = |a j| ^ 2 := (sq_abs (a j)).symm
    rw [this]
    nlinarith [abs_nonneg (a j)]
  let σ : Bool := decide (0 ≤ a j)
  refine ⟨σ, j, ?_⟩
  rw [disagreementProb_signedDictator]
  have hsign : bitSign σ * a j = |a j| := by
    by_cases h0 : 0 ≤ a j
    · simp only [σ, h0, decide_true, bitSign, ↓reduceIte, one_mul, abs_of_nonneg h0]
    · push Not at h0
      simp only [σ, not_le.mpr h0, decide_false, bitSign, Bool.false_eq_true, ↓reduceIte,
        neg_mul, one_mul, abs_of_neg h0]
  rw [hsign]
  linarith

end WeinbergerShayevitzQuadraticLoss
