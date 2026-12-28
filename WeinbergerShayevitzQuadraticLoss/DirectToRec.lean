/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import WeinbergerShayevitzQuadraticLoss.RecursionBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bridge from Direct Bayes SMSE to the Finite Recursion

Proves:
- `smse_bayes_optimal_and_var_form` (C01): exact equivalence of `M_α(f) = ∑ E[(Y_i - Q_i)²]`
  with `∑ E[Q_i (1 - Q_i)]` and Bayes optimality over all sequential predictors `q`;
- For `|r| ≤ 1`, the exact soft-table bridge `n - 4 * smse ((1 - r)/2) f = r² * recGain r (boolToSign f)`;
- Exact formulas `smse_dictator` (C02) and `smse_maj3` (C03);
- For `0 < s ≤ 1`, a table `φ` on `n + 1` bits with `|φ x| ≤ 1` for every `x` and any
  `j : Fin (n + 1)`, let `φ_+` and `φ_-` be the restrictions at `x j = true` and
  `x j = false`, respectively. Then `recGain s φ ≤ 1 + (recGain s φ_+ + recGain s φ_-)/2`.
-/

@[expose] public section

namespace WeinbergerShayevitzQuadraticLoss

open scoped BigOperators

/-- Single-bit BSC(`α`) transition probability `P(Y_i = y | X_i = x)`. -/
def bscBit (α : ℝ) (x y : Bool) : ℝ :=
  if x = y then 1 - α else α

/-- For this and the following soft probabilities, assume `0 ≤ α ≤ 1` and `|φ x| ≤ 1` for all `x`.
The joint probability `P(X = x, Y = y, F = b)` uses advice with conditional probability
`P(F = b | X = x) = (1 + bitSign b * φ x) / 2`, independent of the channel given `X`. -/
noncomputable def softJointProb (α : ℝ) {n : ℕ} (φ : (Fin n → Bool) → ℝ)
    (x y : Fin n → Bool) (b : Bool) : ℝ :=
  jointProb α x y * ((1 + bitSign b * φ x) / 2)

/-- Soft prefix-advice joint probability `P(Y_{<i} = pre, F = b)`. -/
noncomputable def softPrefixProb (α : ℝ) {n : ℕ} (φ : (Fin n → Bool) → ℝ)
    (i : Fin n) (pre : Fin i.val → Bool) (b : Bool) : ℝ :=
  ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
    if ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
    then softJointProb α φ x y b
    else 0

/-- Soft prefix-advice signed imbalance `P(Y_{<i} = pre, Y_i = 1, F = b) - P(Y_{<i} = pre, Y_i = 0, F = b)`. -/
noncomputable def softPrefixDiff (α : ℝ) {n : ℕ} (φ : (Fin n → Bool) → ℝ)
    (i : Fin n) (pre : Fin i.val → Bool) (b : Bool) : ℝ :=
  ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
    if ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
    then softJointProb α φ x y b * bitSign (y i)
    else 0

/-- Total soft prediction gain `∑_{i, pre, b} (diff)² / prob`. -/
noncomputable def softGain (α : ℝ) {n : ℕ} (φ : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ pre : Fin i.val → Bool, ∑ b : Bool,
    (softPrefixDiff α φ i pre b) ^ 2 / softPrefixProb α φ i pre b

/-- Restriction of a table `φ` on `Fin (n + 1) → Bool` by fixing coordinate `j` to `c`. -/
def restrictCoord {n : ℕ} (j : Fin (n + 1)) (c : Bool)
    (φ : (Fin (n + 1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun z => φ (j.insertNth c z)

/-! ### Basic `bscBit`, `bscWeight`, and `jointProb` identities -/

theorem bscBit_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x y : Bool) :
    0 ≤ bscBit α x y := by
  unfold bscBit; split_ifs <;> linarith

theorem bscBit_sum_y (α : ℝ) (x : Bool) :
    bscBit α x true + bscBit α x false = 1 := by
  cases x <;> simp [bscBit]

theorem bscBit_sum_x (α : ℝ) (y : Bool) :
    bscBit α true y + bscBit α false y = 1 := by
  cases y <;> simp [bscBit]

theorem bscBit_corr (r : ℝ) (x y : Bool) :
    bscBit ((1 - r) / 2) x y = (1 + r * bitSign x * bitSign y) / 2 := by
  cases x <;> cases y <;> simp [bscBit, bitSign] <;> ring

theorem bscBit_sum_y_sign (α : ℝ) (x : Bool) :
    bscBit α x true * bitSign true + bscBit α x false * bitSign false =
      (1 - 2 * α) * bitSign x := by
  cases x <;> simp [bscBit, bitSign] <;> ring

theorem bscWeight_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {n : ℕ}
    (x y : Fin n → Bool) : 0 ≤ bscWeight α x y := by
  unfold bscWeight
  exact Finset.prod_nonneg fun i _ => bscBit_nonneg hα0 hα1 (x i) (y i)

theorem jointProb_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {n : ℕ}
    (x y : Fin n → Bool) : 0 ≤ jointProb α x y := by
  unfold jointProb
  exact mul_nonneg (by positivity) (bscWeight_nonneg hα0 hα1 x y)

theorem bscWeight_succ (α : ℝ) {n : ℕ} (x0 y0 : Bool) (z w : Fin n → Bool) :
    bscWeight α (Fin.cons x0 z) (Fin.cons y0 w) =
      bscBit α x0 y0 * bscWeight α z w := by
  unfold bscWeight bscBit
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem bscWeight_insertNth (α : ℝ) {n : ℕ} (j : Fin (n + 1)) (x0 y0 : Bool)
    (z w : Fin n → Bool) :
    bscWeight α (j.insertNth x0 z) (j.insertNth y0 w) =
      bscBit α x0 y0 * bscWeight α z w := by
  unfold bscWeight bscBit
  rw [Fin.prod_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem sum_bscWeight_y (α : ℝ) :
    ∀ {n : ℕ} (x : Fin n → Bool), ∑ y : Fin n → Bool, bscWeight α x y = 1
  | 0, x => by
    have hu : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
    rw [hu, Finset.sum_singleton]
    simp [bscWeight]
  | k + 1, x => by
    rw [sum_cube_succ]
    have hx : x = Fin.cons (x 0) (fun i => x i.succ) := (Fin.cons_self_tail x).symm
    conv_lhs => rw [hx]
    simp_rw [bscWeight_succ, ← Finset.mul_sum, sum_bscWeight_y]
    simpa [mul_one] using bscBit_sum_y α (x 0)

theorem sum_jointProb_xy (α : ℝ) {n : ℕ} :
    ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, jointProb α x y = 1 := by
  unfold jointProb
  have h1 : ∀ x : Fin n → Bool,
      ∑ y : Fin n → Bool, (1 / (2 : ℝ) ^ n) * bscWeight α x y = 1 / (2 : ℝ) ^ n := by
    intro x; rw [← Finset.mul_sum, sum_bscWeight_y, mul_one]
  simp_rw [h1]
  have h2 := cubeAvg_const (n := n) (1 : ℝ)
  unfold cubeAvg at h2
  simp at h2 ⊢

/-- Explicit equivalence splitting off coordinate `j` of `Fin (n + 1) → Bool`. -/
private def insertNthBoolEquiv {n : ℕ} (j : Fin (n + 1)) :
    Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun p := j.insertNth (α := fun _ => Bool) p.1 p.2
  invFun x := (x j, j.removeNth x)
  left_inv p := Prod.ext
    (Fin.insertNth_apply_same (α := fun _ => Bool) j p.1 p.2)
    (Fin.removeNth_insertNth (α := fun _ => Bool) j p.1 p.2)
  right_inv x := Fin.insertNth_self_removeNth (α := fun _ => Bool) j x

theorem sum_cube_insertNth {n : ℕ} (j : Fin (n + 1)) (φ : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x : Fin (n + 1) → Bool, φ x =
      (∑ z : Fin n → Bool, φ (j.insertNth (α := fun _ => Bool) true z)) +
      (∑ z : Fin n → Bool, φ (j.insertNth (α := fun _ => Bool) false z)) := by
  rw [← Equiv.sum_comp (insertNthBoolEquiv j), Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-! ### C01: Conditional-variance form and Bayes optimality of `smse` -/

theorem sum_partition_prefix_advice {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n)
    (F : (Fin n → Bool) → (Fin n → Bool) → ℝ) :
    ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, F x y =
      ∑ pre : Fin i.val → Bool, ∑ b : Bool,
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          if f x = b ∧ ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
          then F x y
          else 0 := by
  have hswap :
      (∑ pre : Fin i.val → Bool, ∑ b : Bool,
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          if f x = b ∧ ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
          then F x y else 0) =
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        ∑ pre : Fin i.val → Bool, ∑ b : Bool,
          if f x = b ∧ ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
          then F x y else 0 := by
    trans (∑ pre : Fin i.val → Bool, ∑ x : Fin n → Bool, ∑ b : Bool, ∑ y : Fin n → Bool,
      if f x = b ∧ ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
      then F x y else 0)
    · apply Finset.sum_congr rfl; intro pre _; rw [Finset.sum_comm]
    trans (∑ pre : Fin i.val → Bool, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ b : Bool,
      if f x = b ∧ ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
      then F x y else 0)
    · apply Finset.sum_congr rfl; intro pre _
      apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_comm]
  rw [hswap]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  let py : Fin i.val → Bool := fun j => y ⟨j.val, lt_trans j.isLt i.isLt⟩
  have hinner :
      (∑ pre : Fin i.val → Bool, ∑ b : Bool,
        if f x = b ∧ ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
        then F x y else 0) = F x y := by
    rw [Finset.sum_eq_single py]
    · rw [Finset.sum_eq_single (f x)]
      · simp [py]
      · intro b _ hb
        simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro pre _ hpre
      apply Finset.sum_eq_zero; intro b _
      have hne : ¬ (∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j) := by
        intro h; exact hpre (funext fun j => (h j).symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact hinner.symm

theorem prefixAdviceProb_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) (pre : Fin i.val → Bool) (b : Bool) :
    0 ≤ prefixAdviceProb α f i pre b := by
  unfold prefixAdviceProb
  apply Finset.sum_nonneg; intro x _
  apply Finset.sum_nonneg; intro y _
  split_ifs
  · exact jointProb_nonneg hα0 hα1 x y
  · exact le_rfl

theorem prefixAdviceNextOneProb_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) (pre : Fin i.val → Bool) (b : Bool) :
    0 ≤ prefixAdviceNextOneProb α f i pre b := by
  unfold prefixAdviceNextOneProb
  apply Finset.sum_nonneg; intro x _
  apply Finset.sum_nonneg; intro y _
  split_ifs
  · exact jointProb_nonneg hα0 hα1 x y
  · exact le_rfl

theorem prefixAdviceNextOneProb_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) (pre : Fin i.val → Bool) (b : Bool) :
    prefixAdviceNextOneProb α f i pre b ≤ prefixAdviceProb α f i pre b := by
  unfold prefixAdviceNextOneProb prefixAdviceProb
  apply Finset.sum_le_sum; intro x _
  apply Finset.sum_le_sum; intro y _
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h1.2.1⟩ h2
  · exact jointProb_nonneg hα0 hα1 x y
  · exact le_rfl

theorem bucket_sq_err_eq {α : ℝ} {n : ℕ} (f : (Fin n → Bool) → Bool)
    (i : Fin n) (pre : Fin i.val → Bool) (b : Bool) (c : ℝ) :
    (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
      if f x = b ∧ ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
      then jointProb α x y * (bitVal (y i) - c) ^ 2
      else 0) =
    prefixAdviceNextOneProb α f i pre b * (1 - c) ^ 2 +
      (prefixAdviceProb α f i pre b - prefixAdviceNextOneProb α f i pre b) * c ^ 2 := by
  unfold prefixAdviceNextOneProb prefixAdviceProb
  have h1 :
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        if f x = b ∧ (∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j) ∧ y i = true
        then jointProb α x y else 0) * (1 - c) ^ 2 +
      ((∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          if f x = b ∧ ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
          then jointProb α x y else 0) -
       (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          if f x = b ∧ (∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j) ∧ y i = true
          then jointProb α x y else 0)) * c ^ 2 =
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        ((if f x = b ∧ (∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j) ∧ y i = true
          then jointProb α x y else 0) * (1 - c) ^ 2 +
         ((if f x = b ∧ ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
           then jointProb α x y else 0) -
          (if f x = b ∧ (∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j) ∧ y i = true
           then jointProb α x y else 0)) * c ^ 2) := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [h1]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  by_cases hm : f x = b ∧ ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
  · cases hy : y i <;> simp [hm, bitVal]
  · have hm' : ¬ (f x = b ∧ (∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j) ∧
        y i = true) := fun h => hm ⟨h.1, h.2.1⟩
    simp [hm, hm']

theorem seqPredError_decomp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {n : ℕ} (f : (Fin n → Bool) → Bool)
    (q : (i : Fin n) → (Fin i.val → Bool) → Bool → ℝ) :
    seqPredError α f q =
      (∑ i : Fin n, ∑ pre : Fin i.val → Bool, ∑ b : Bool,
        prefixAdviceProb α f i pre b *
          bayesPredictor α f i pre b * (1 - bayesPredictor α f i pre b)) +
      (∑ i : Fin n, ∑ pre : Fin i.val → Bool, ∑ b : Bool,
        prefixAdviceProb α f i pre b *
          (q i pre b - bayesPredictor α f i pre b) ^ 2) := by
  unfold seqPredError
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [sum_partition_prefix_advice f i]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro pre _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _
  have hconst :
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        if f x = b ∧ ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
        then jointProb α x y *
          (bitVal (y i) - q i (fun j => y ⟨j.val, lt_trans j.isLt i.isLt⟩) (f x)) ^ 2
        else 0) =
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        if f x = b ∧ ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
        then jointProb α x y * (bitVal (y i) - q i pre b) ^ 2
        else 0 := by
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    split_ifs with hm
    · have hp : (fun j : Fin i.val => y ⟨j.val, lt_trans j.isLt i.isLt⟩) = pre := funext hm.2
      rw [hm.1, hp]
    · rfl
  rw [hconst, bucket_sq_err_eq]
  set p := prefixAdviceProb α f i pre b
  set p1 := prefixAdviceNextOneProb α f i pre b
  have hp0 : 0 ≤ p := prefixAdviceProb_nonneg hα0 hα1 f i pre b
  have hp10 : 0 ≤ p1 := prefixAdviceNextOneProb_nonneg hα0 hα1 f i pre b
  have hp1le : p1 ≤ p := prefixAdviceNextOneProb_le hα0 hα1 f i pre b
  unfold bayesPredictor
  change p1 * (1 - q i pre b) ^ 2 + (p - p1) * (q i pre b) ^ 2 =
    p * (p1 / p) * (1 - p1 / p) + p * (q i pre b - p1 / p) ^ 2
  rcases eq_or_lt_of_le hp0 with hpz | hppos
  · have hp1z : p1 = 0 := by linarith
    simp [← hpz, hp1z]
  · field_simp [ne_of_gt hppos]
    ring

/-- C01: Exact conditional-variance form of `smse` and Bayes optimality over all
sequential predictors `q`. -/
theorem smse_bayes_optimal_and_var_form
    {n : ℕ} (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (f : (Fin n → Bool) → Bool) :
    smse α f =
      ∑ i : Fin n, ∑ pre : Fin i.val → Bool, ∑ b : Bool,
        prefixAdviceProb α f i pre b *
          bayesPredictor α f i pre b * (1 - bayesPredictor α f i pre b) ∧
    ∀ q : (i : Fin n) → (Fin i.val → Bool) → Bool → ℝ,
      smse α f ≤ seqPredError α f q := by
  have hsmse : smse α f =
      ∑ i : Fin n, ∑ pre : Fin i.val → Bool, ∑ b : Bool,
        prefixAdviceProb α f i pre b *
          bayesPredictor α f i pre b * (1 - bayesPredictor α f i pre b) := by
    unfold smse
    rw [seqPredError_decomp hα0 hα1 f (bayesPredictor α f)]
    simp
  refine ⟨hsmse, ?_⟩
  intro q
  rw [hsmse, seqPredError_decomp hα0 hα1 f q]
  have hnonneg :
      0 ≤ ∑ i : Fin n, ∑ pre : Fin i.val → Bool, ∑ b : Bool,
        prefixAdviceProb α f i pre b * (q i pre b - bayesPredictor α f i pre b) ^ 2 := by
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro pre _
    apply Finset.sum_nonneg; intro b _
    exact mul_nonneg (prefixAdviceProb_nonneg hα0 hα1 f i pre b) (sq_nonneg _)
  linarith

/-! ### Exact bridge `n - 4 * smse α f = softGain α (boolToSign f)` -/

theorem softJointProb_boolToSign (α : ℝ) {n : ℕ} (f : (Fin n → Bool) → Bool)
    (x y : Fin n → Bool) (b : Bool) :
    softJointProb α (boolToSign f) x y b = if f x = b then jointProb α x y else 0 := by
  unfold softJointProb boolToSign
  cases hfx : f x <;> cases b <;> simp [bitSign]

theorem softPrefixProb_boolToSign (α : ℝ) {n : ℕ} (f : (Fin n → Bool) → Bool)
    (i : Fin n) (pre : Fin i.val → Bool) (b : Bool) :
    softPrefixProb α (boolToSign f) i pre b = prefixAdviceProb α f i pre b := by
  unfold softPrefixProb prefixAdviceProb
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  rw [softJointProb_boolToSign]
  by_cases h1 : f x = b <;> by_cases h2 : ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem softPrefixDiff_boolToSign (α : ℝ) {n : ℕ} (f : (Fin n → Bool) → Bool)
    (i : Fin n) (pre : Fin i.val → Bool) (b : Bool) :
    softPrefixDiff α (boolToSign f) i pre b =
      2 * prefixAdviceNextOneProb α f i pre b - prefixAdviceProb α f i pre b := by
  unfold softPrefixDiff prefixAdviceNextOneProb prefixAdviceProb
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro y _
  rw [softJointProb_boolToSign]
  by_cases h1 : f x = b <;>
    by_cases h2 : ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j <;>
    cases hy : y i <;>
    simp [h1, h2, bitSign]; ring

theorem sum_prefixAdviceProb_eq_one (α : ℝ) {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    ∑ pre : Fin i.val → Bool, ∑ b : Bool, prefixAdviceProb α f i pre b = 1 := by
  unfold prefixAdviceProb
  rw [← sum_partition_prefix_advice f i (fun x y => jointProb α x y)]
  exact sum_jointProb_xy α

theorem sub_four_smse_eq_softGain {n : ℕ} (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (f : (Fin n → Bool) → Bool) :
    (n : ℝ) - 4 * smse α f = softGain α (boolToSign f) := by
  rw [(smse_bayes_optimal_and_var_form α hα0 hα1 f).1]
  unfold softGain
  have hn : (n : ℝ) = ∑ i : Fin n, ∑ pre : Fin i.val → Bool, ∑ b : Bool,
      prefixAdviceProb α f i pre b := by
    simp only [sum_prefixAdviceProb_eq_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  conv_lhs => rw [hn]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro pre _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro b _
  rw [softPrefixProb_boolToSign, softPrefixDiff_boolToSign]
  set p := prefixAdviceProb α f i pre b
  set p1 := prefixAdviceNextOneProb α f i pre b
  have hp0 : 0 ≤ p := prefixAdviceProb_nonneg hα0 hα1 f i pre b
  have hp10 : 0 ≤ p1 := prefixAdviceNextOneProb_nonneg hα0 hα1 f i pre b
  have hp1le : p1 ≤ p := prefixAdviceNextOneProb_le hα0 hα1 f i pre b
  unfold bayesPredictor
  change p - 4 * (p * (p1 / p) * (1 - p1 / p)) = (2 * p1 - p) ^ 2 / p
  rcases eq_or_lt_of_le hp0 with hpz | hppos
  · have hp1z : p1 = 0 := by linarith
    simp [← hpz, hp1z]
  · field_simp [ne_of_gt hppos]
    ring

/-! ### Exact recursion identity `softGain ((1 - r)/2) φ = r² * recGain r φ` for `|r| ≤ 1` and `IsBoundedTable φ` -/

theorem softPrefixProb_zero {n : ℕ} (r : ℝ) (φ : (Fin (n + 1) → Bool) → ℝ)
    (pre : Fin (0 : Fin (n + 1)).val → Bool) (b : Bool) :
    softPrefixProb ((1 - r) / 2) φ 0 pre b = (1 + bitSign b * cubeAvg φ) / 2 := by
  unfold softPrefixProb softJointProb
  have htrue : ∀ (y : Fin (n + 1) → Bool),
      (∀ j : Fin (0 : Fin (n + 1)).val, y ⟨j.val, lt_trans j.isLt (0 : Fin (n + 1)).isLt⟩ = pre j) :=
    fun _ j => Fin.elim0 j
  have hite : ∀ (x y : Fin (n + 1) → Bool),
      (if ∀ j : Fin (0 : Fin (n + 1)).val, y ⟨j.val, lt_trans j.isLt (0 : Fin (n + 1)).isLt⟩ = pre j
       then jointProb ((1 - r) / 2) x y * ((1 + bitSign b * φ x) / 2) else 0) =
      jointProb ((1 - r) / 2) x y * ((1 + bitSign b * φ x) / 2) :=
    fun _ y => ite_eq_left_iff.mpr fun h => absurd (htrue y) h
  simp_rw [hite, ← Finset.sum_mul]
  unfold jointProb
  simp_rw [← Finset.mul_sum, sum_bscWeight_y, mul_one]
  have hfun : (∑ x : Fin (n + 1) → Bool, (1 / (2 : ℝ) ^ (n + 1)) * ((1 + bitSign b * φ x) / 2)) =
      (1 / (2 : ℝ) ^ (n + 1)) * ∑ x : Fin (n + 1) → Bool, ((1 + bitSign b * φ x) / 2) := by
    rw [Finset.mul_sum]
  rw [hfun]
  change cubeAvg (fun x => (1 + bitSign b * φ x) / 2) = (1 + bitSign b * cubeAvg φ) / 2
  simp_rw [div_eq_mul_inv]
  rw [cubeAvg_mul_right, cubeAvg_add, cubeAvg_const, cubeAvg_mul_left]

theorem softPrefixDiff_zero {n : ℕ} (r : ℝ) (φ : (Fin (n + 1) → Bool) → ℝ)
    (pre : Fin (0 : Fin (n + 1)).val → Bool) (b : Bool) :
    softPrefixDiff ((1 - r) / 2) φ 0 pre b = bitSign b * r * cubeAvg (splitB φ) / 2 := by
  unfold softPrefixDiff softJointProb
  have htrue : ∀ (y : Fin (n + 1) → Bool),
      (∀ j : Fin (0 : Fin (n + 1)).val, y ⟨j.val, lt_trans j.isLt (0 : Fin (n + 1)).isLt⟩ = pre j) :=
    fun _ j => Fin.elim0 j
  have hite : ∀ (x y : Fin (n + 1) → Bool),
      (if ∀ j : Fin (0 : Fin (n + 1)).val, y ⟨j.val, lt_trans j.isLt (0 : Fin (n + 1)).isLt⟩ = pre j
       then jointProb ((1 - r) / 2) x y * ((1 + bitSign b * φ x) / 2) * bitSign (y 0) else 0) =
      jointProb ((1 - r) / 2) x y * ((1 + bitSign b * φ x) / 2) * bitSign (y 0) :=
    fun _ y => ite_eq_left_iff.mpr fun h => absurd (htrue y) h
  simp_rw [hite]
  have hinner : ∀ x : Fin (n + 1) → Bool,
      ∑ y : Fin (n + 1) → Bool, jointProb ((1 - r) / 2) x y * ((1 + bitSign b * φ x) / 2) *
        bitSign (y 0) =
      (1 / (2 : ℝ) ^ (n + 1)) * ((1 + bitSign b * φ x) / 2) * (r * bitSign (x 0)) := by
    intro x
    rw [sum_cube_succ]
    have hx : x = Fin.cons (x 0) (fun i => x i.succ) := (Fin.cons_self_tail x).symm
    conv_lhs => rw [hx]
    simp only [jointProb, bscWeight_succ, Fin.cons_zero]
    have hpull1 :
        (∑ z : Fin n → Bool,
          (1 / (2 : ℝ) ^ (n + 1)) * (bscBit ((1 - r) / 2) (x 0) true * bscWeight ((1 - r) / 2)
            (fun i => x i.succ) z) *
            ((1 + bitSign b * φ (Fin.cons (x 0) (fun i => x i.succ))) / 2) * bitSign true) =
        (1 / (2 : ℝ) ^ (n + 1)) * ((1 + bitSign b * φ (Fin.cons (x 0) (fun i => x i.succ))) / 2) *
          (bscBit ((1 - r) / 2) (x 0) true * bitSign true) *
          ∑ z : Fin n → Bool, bscWeight ((1 - r) / 2) (fun i => x i.succ) z := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
    have hpull2 :
        (∑ z : Fin n → Bool,
          (1 / (2 : ℝ) ^ (n + 1)) * (bscBit ((1 - r) / 2) (x 0) false * bscWeight ((1 - r) / 2)
            (fun i => x i.succ) z) *
            ((1 + bitSign b * φ (Fin.cons (x 0) (fun i => x i.succ))) / 2) * bitSign false) =
        (1 / (2 : ℝ) ^ (n + 1)) * ((1 + bitSign b * φ (Fin.cons (x 0) (fun i => x i.succ))) / 2) *
          (bscBit ((1 - r) / 2) (x 0) false * bitSign false) *
          ∑ z : Fin n → Bool, bscWeight ((1 - r) / 2) (fun i => x i.succ) z := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
    rw [hpull1, hpull2, sum_bscWeight_y, mul_one, mul_one, ← hx]
    have hsign := bscBit_sum_y_sign ((1 - r) / 2) (x 0)
    have hr : 1 - 2 * ((1 - r) / 2) = r := by ring
    rw [hr] at hsign
    rw [← mul_add, hsign]
  simp_rw [hinner]
  have hpull : (∑ x : Fin (n + 1) → Bool,
      (1 / (2 : ℝ) ^ (n + 1)) * ((1 + bitSign b * φ x) / 2) * (r * bitSign (x 0))) =
      cubeAvg (fun x => ((1 + bitSign b * φ x) / 2) * (r * bitSign (x 0))) := by
    unfold cubeAvg
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring
  rw [hpull]
  rw [cubeAvg_succ]
  simp only [Fin.cons_zero, bitSign, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
  have hfun :
      (cubeAvg (fun z => (1 + (if b then (1 : ℝ) else -1) * φ (Fin.cons true z)) / 2 * r) +
       cubeAvg (fun z => (1 + (if b then (1 : ℝ) else -1) * φ (Fin.cons false z)) / 2 * -r)) / 2 =
      (if b then (1 : ℝ) else -1) * r * cubeAvg (splitB φ) / 2 := by
    rw [← cubeAvg_add]
    have hpt :
        (fun z => (1 + (if b then (1 : ℝ) else -1) * φ (Fin.cons true z)) / 2 * r +
          (1 + (if b then (1 : ℝ) else -1) * φ (Fin.cons false z)) / 2 * -r) =
        fun z => ((if b then (1 : ℝ) else -1) * r) * splitB φ z := by
      funext z; unfold splitB; ring
    rw [hpt, cubeAvg_mul_left]
  simpa [bitSign] using hfun

theorem softPrefixProb_succ {n : ℕ} (r : ℝ) (φ : (Fin (n + 1) → Bool) → ℝ)
    (k : Fin n) (y0 : Bool) (pre' : Fin k.val → Bool) (b : Bool) :
    softPrefixProb ((1 - r) / 2) φ k.succ (Fin.cons y0 pre') b =
      (1 / 2) * softPrefixProb ((1 - r) / 2)
        (fun z => splitA φ z + r * bitSign y0 * splitB φ z) k pre' b := by
  unfold softPrefixProb
  rw [sum_cube_succ]
  have hstep : ∀ x0 : Bool, ∀ z : Fin n → Bool,
      (∑ y : Fin (n + 1) → Bool,
        if ∀ j : Fin k.succ.val, y ⟨j.val, lt_trans j.isLt k.succ.isLt⟩ =
            Fin.cons (α := fun _ => Bool) y0 pre' j
        then softJointProb ((1 - r) / 2) φ (Fin.cons x0 z) y b else 0) =
      ∑ w : Fin n → Bool,
        if ∀ j : Fin k.val, w ⟨j.val, lt_trans j.isLt k.isLt⟩ = pre' j
        then softJointProb ((1 - r) / 2) φ (Fin.cons x0 z) (Fin.cons y0 w) b else 0 := by
    intro x0 z
    rw [sum_cube_succ]
    have hiff : ∀ (y0' : Bool) (w : Fin n → Bool),
        (∀ j : Fin k.succ.val,
          (Fin.cons (α := fun _ => Bool) y0' w) ⟨j.val, lt_trans j.isLt k.succ.isLt⟩ =
            Fin.cons (α := fun _ => Bool) y0 pre' j) ↔
        (y0' = y0 ∧ ∀ j : Fin k.val, w ⟨j.val, lt_trans j.isLt k.isLt⟩ = pre' j) := by
      intro y0' w
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · simpa using h ⟨0, Nat.succ_pos k.val⟩
        · intro j
          have hj := h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          have h1 : (⟨j.val + 1, lt_trans (Nat.succ_lt_succ j.isLt) k.succ.isLt⟩ : Fin (n + 1)) =
              (⟨j.val, lt_trans j.isLt k.isLt⟩ : Fin n).succ := rfl
          have h2 : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (k.val + 1)) = j.succ := rfl
          rw [h1, Fin.cons_succ] at hj
          change w ⟨j.val, lt_trans j.isLt k.isLt⟩ =
            Fin.cons (α := fun _ => Bool) y0 pre' j.succ at hj
          rwa [Fin.cons_succ] at hj
      · rintro ⟨rfl, hw⟩ j
        cases j using Fin.cases with
        | zero => simp
        | succ j' =>
          have h1 : (⟨j'.succ.val, lt_trans j'.succ.isLt k.succ.isLt⟩ : Fin (n + 1)) =
              (⟨j'.val, lt_trans j'.isLt k.isLt⟩ : Fin n).succ := rfl
          rw [h1, Fin.cons_succ, Fin.cons_succ]
          exact hw j'
    simp_rw [hiff]
    cases y0 <;> simp
  simp_rw [hstep, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro w _
  by_cases hp : ∀ j : Fin k.val, w ⟨j.val, lt_trans j.isLt k.isLt⟩ = pre' j
  · simp only [hp]
    unfold softJointProb jointProb
    rw [bscWeight_succ, bscWeight_succ, bscBit_corr, bscBit_corr, pow_succ]
    unfold splitA splitB
    cases y0 <;> cases b <;> cases w k <;> simp [bitSign] <;> ring
  · simp [hp]

theorem softPrefixDiff_succ {n : ℕ} (r : ℝ) (φ : (Fin (n + 1) → Bool) → ℝ)
    (k : Fin n) (y0 : Bool) (pre' : Fin k.val → Bool) (b : Bool) :
    softPrefixDiff ((1 - r) / 2) φ k.succ (Fin.cons y0 pre') b =
      (1 / 2) * softPrefixDiff ((1 - r) / 2)
        (fun z => splitA φ z + r * bitSign y0 * splitB φ z) k pre' b := by
  unfold softPrefixDiff
  rw [sum_cube_succ]
  have hstep : ∀ x0 : Bool, ∀ z : Fin n → Bool,
      (∑ y : Fin (n + 1) → Bool,
        if ∀ j : Fin k.succ.val, y ⟨j.val, lt_trans j.isLt k.succ.isLt⟩ =
            Fin.cons (α := fun _ => Bool) y0 pre' j
        then softJointProb ((1 - r) / 2) φ (Fin.cons x0 z) y b * bitSign (y k.succ) else 0) =
      ∑ w : Fin n → Bool,
        if ∀ j : Fin k.val, w ⟨j.val, lt_trans j.isLt k.isLt⟩ = pre' j
        then softJointProb ((1 - r) / 2) φ (Fin.cons x0 z) (Fin.cons y0 w) b * bitSign (w k)
        else 0 := by
    intro x0 z
    rw [sum_cube_succ]
    have hiff : ∀ (y0' : Bool) (w : Fin n → Bool),
        (∀ j : Fin k.succ.val,
          (Fin.cons (α := fun _ => Bool) y0' w) ⟨j.val, lt_trans j.isLt k.succ.isLt⟩ =
            Fin.cons (α := fun _ => Bool) y0 pre' j) ↔
        (y0' = y0 ∧ ∀ j : Fin k.val, w ⟨j.val, lt_trans j.isLt k.isLt⟩ = pre' j) := by
      intro y0' w
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · simpa using h ⟨0, Nat.succ_pos k.val⟩
        · intro j
          have hj := h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          have h1 : (⟨j.val + 1, lt_trans (Nat.succ_lt_succ j.isLt) k.succ.isLt⟩ : Fin (n + 1)) =
              (⟨j.val, lt_trans j.isLt k.isLt⟩ : Fin n).succ := rfl
          rw [h1, Fin.cons_succ] at hj
          change w ⟨j.val, lt_trans j.isLt k.isLt⟩ =
            Fin.cons (α := fun _ => Bool) y0 pre' j.succ at hj
          rwa [Fin.cons_succ] at hj
      · rintro ⟨rfl, hw⟩ j
        cases j using Fin.cases with
        | zero => simp
        | succ j' =>
          have h1 : (⟨j'.succ.val, lt_trans j'.succ.isLt k.succ.isLt⟩ : Fin (n + 1)) =
              (⟨j'.val, lt_trans j'.isLt k.isLt⟩ : Fin n).succ := rfl
          rw [h1, Fin.cons_succ, Fin.cons_succ]
          exact hw j'
    simp_rw [hiff, Fin.cons_succ]
    cases y0 <;> simp
  simp_rw [hstep, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro w _
  by_cases hp : ∀ j : Fin k.val, w ⟨j.val, lt_trans j.isLt k.isLt⟩ = pre' j
  · simp only [hp]
    unfold softJointProb jointProb
    rw [bscWeight_succ, bscWeight_succ, bscBit_corr, bscBit_corr, pow_succ]
    unfold splitA splitB
    cases y0 <;> cases b <;> cases w k <;> simp [bitSign] <;> ring
  · simp [hp]

theorem softGain_eq_sq_mul_recGain {r : ℝ} (hr : |r| ≤ 1) :
    ∀ {n : ℕ} {φ : (Fin n → Bool) → ℝ},
      IsBoundedTable φ → softGain ((1 - r) / 2) φ = r ^ 2 * recGain r φ
  | 0, φ, _ => by simp [softGain, recGain]
  | k + 1, φ, hφ => by
    unfold softGain
    rw [Fin.sum_univ_succ]
    -- Term i = 0
    have hterm0 :
        (∑ pre : Fin (0 : Fin (k + 1)).val → Bool, ∑ b : Bool,
          (softPrefixDiff ((1 - r) / 2) φ 0 pre b) ^ 2 /
            softPrefixProb ((1 - r) / 2) φ 0 pre b) =
        r ^ 2 * stepJ (cubeAvg φ) (cubeAvg (splitB φ)) := by
      have huniq : ∀ pre : Fin (0 : Fin (k + 1)).val → Bool,
          (∑ b : Bool, (softPrefixDiff ((1 - r) / 2) φ 0 pre b) ^ 2 /
            softPrefixProb ((1 - r) / 2) φ 0 pre b) =
          r ^ 2 * stepJ (cubeAvg φ) (cubeAvg (splitB φ)) := by
        intro pre
        rw [Fintype.sum_bool, softPrefixDiff_zero, softPrefixDiff_zero,
          softPrefixProb_zero, softPrefixProb_zero]
        simp only [bitSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
        rw [stepJ_eq_half_sum (abs_avg_add_splitB_le_one hφ) (abs_avg_sub_splitB_le_one hφ)]
        have hratio : ∀ (a b : ℝ), (a / 2) ^ 2 / (b / 2) = a ^ 2 / b / 2 := by
          intro a b
          by_cases hb : b = 0
          · simp [hb]
          · field_simp [hb]
        have hneg : (-(r * cubeAvg (splitB φ)) / 2) ^ 2 = (r * cubeAvg (splitB φ) / 2) ^ 2 := by
          ring
        rw [hneg, hratio, hratio]
        have h1 : (r * cubeAvg (splitB φ)) ^ 2 / (1 + cubeAvg φ) =
            r ^ 2 * ((cubeAvg (splitB φ)) ^ 2 / (1 + cubeAvg φ)) := by ring
        have h2 : (r * cubeAvg (splitB φ)) ^ 2 / (1 + -cubeAvg φ) =
            r ^ 2 * ((cubeAvg (splitB φ)) ^ 2 / (1 - cubeAvg φ)) := by
          have : 1 + -cubeAvg φ = 1 - cubeAvg φ := by ring
          rw [this]; ring
        rw [h1, h2]; ring
      simp_rw [huniq]
      let p0 : Fin (0 : Fin (k + 1)).val → Bool := fun j => Fin.elim0 j
      have hu : (Finset.univ : Finset (Fin (0 : Fin (k + 1)).val → Bool)) = {p0} := by
        ext pre
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact Fin.elim0 i
      rw [hu, Finset.sum_singleton]
    -- Terms i = Fin.succ j
    have htail :
        (∑ j : Fin k, ∑ pre : Fin j.succ.val → Bool, ∑ b : Bool,
          (softPrefixDiff ((1 - r) / 2) φ j.succ pre b) ^ 2 /
            softPrefixProb ((1 - r) / 2) φ j.succ pre b) =
        (softGain ((1 - r) / 2) (fun z => splitA φ z + r * splitB φ z) +
         softGain ((1 - r) / 2) (fun z => splitA φ z - r * splitB φ z)) / 2 := by
      have hstep : ∀ j : Fin k,
          (∑ pre : Fin j.succ.val → Bool, ∑ b : Bool,
            (softPrefixDiff ((1 - r) / 2) φ j.succ pre b) ^ 2 /
              softPrefixProb ((1 - r) / 2) φ j.succ pre b) =
          ((∑ pre' : Fin j.val → Bool, ∑ b : Bool,
              (softPrefixDiff ((1 - r) / 2) (fun z => splitA φ z + r * splitB φ z) j pre' b) ^ 2 /
                softPrefixProb ((1 - r) / 2) (fun z => splitA φ z + r * splitB φ z) j pre' b) +
           (∑ pre' : Fin j.val → Bool, ∑ b : Bool,
              (softPrefixDiff ((1 - r) / 2) (fun z => splitA φ z - r * splitB φ z) j pre' b) ^ 2 /
                softPrefixProb ((1 - r) / 2) (fun z => splitA φ z - r * splitB φ z) j pre' b)) /
            2 := by
        intro j
        change (∑ pre : Fin (j.val + 1) → Bool, ∑ b : Bool,
            (softPrefixDiff ((1 - r) / 2) φ j.succ pre b) ^ 2 /
              softPrefixProb ((1 - r) / 2) φ j.succ pre b) = _
        rw [sum_cube_succ (n := j.val)]
        simp_rw [softPrefixDiff_succ, softPrefixProb_succ]
        have hdiv : ∀ (u v : ℝ), ((1 / 2) * u) ^ 2 / ((1 / 2) * v) = (1 / 2) * (u ^ 2 / v) := by
          intro u v
          by_cases hv : v = 0
          · simp [hv]
          · field_simp [hv]
        simp_rw [hdiv, ← Finset.mul_sum]
        have htrue : (fun z => splitA φ z + r * bitSign true * splitB φ z) =
            fun z => splitA φ z + r * splitB φ z := by
          funext z; simp [bitSign]
        have hfalse : (fun z => splitA φ z + r * bitSign false * splitB φ z) =
            fun z => splitA φ z - r * splitB φ z := by
          funext z; simp [bitSign]; ring
        rw [htrue, hfalse]
        ring
      simp_rw [hstep, ← Finset.sum_div, Finset.sum_add_distrib]
      rfl
    rw [hterm0, htail]
    have hcp := softGain_eq_sq_mul_recGain hr (isBoundedTable_child hφ hr)
    have hcm := softGain_eq_sq_mul_recGain hr
      (isBoundedTable_child hφ (by simpa [abs_neg] using hr : |-r| ≤ 1))
    have hcm' :
        softGain ((1 - r) / 2) (fun z => splitA φ z - r * splitB φ z) =
        r ^ 2 * recGain r (fun z => splitA φ z - r * splitB φ z) := by
      simpa [sub_eq_add_neg, neg_mul] using hcm
    rw [hcp, hcm']
    simp only [recGain]
    ring

theorem sub_four_smse_eq_sq_mul_recGain {n : ℕ} (f : (Fin n → Bool) → Bool)
    {r : ℝ} (hr : |r| ≤ 1) :
    (n : ℝ) - 4 * smse ((1 - r) / 2) f = r ^ 2 * recGain r (boolToSign f) := by
  have hr' := abs_le.mp hr
  rw [sub_four_smse_eq_softGain ((1 - r) / 2) (by linarith) (by linarith) f]
  exact softGain_eq_sq_mul_recGain hr (isBoundedTable_boolToSign f)

theorem normGain_eq_recGain {n : ℕ} (f : (Fin n → Bool) → Bool)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    normGain r f = recGain r (boolToSign f) := by
  unfold normGain
  rw [sub_four_smse_eq_sq_mul_recGain f (abs_le.mpr ⟨by linarith, hr1⟩)]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hr0)
  field_simp [hr2]

/-! ### C02 and C03: Exact SMSE formulas for signed dictators and `Maj_3` -/

theorem recGain_signedDictator (r : ℝ) :
    ∀ {n : ℕ} (j : Fin n) (σ : Bool),
      recGain r (boolToSign (signedDictator σ j)) = 1
  | 0, j, _ => Fin.elim0 j
  | k + 1, j, σ => by
    cases j using Fin.cases with
    | zero =>
      simp only [recGain]
      have hA : splitA (boolToSign (signedDictator σ (0 : Fin (k + 1)))) =
          fun _ : Fin k → Bool => (0 : ℝ) := by
        funext z; cases σ <;> simp [splitA, boolToSign, signedDictator, bitSign]
      have hB : splitB (boolToSign (signedDictator σ (0 : Fin (k + 1)))) =
          fun _ : Fin k → Bool => bitSign σ := by
        funext z
        cases σ
        · simp [splitB, boolToSign, signedDictator, bitSign]; norm_num
        · simp [splitB, boolToSign, signedDictator, bitSign]
      have havg : cubeAvg (boolToSign (signedDictator σ (0 : Fin (k + 1)))) = 0 := by
        rw [← cubeAvg_splitA, hA, cubeAvg_zero]
      have hd : cubeAvg (splitB (boolToSign (signedDictator σ (0 : Fin (k + 1))))) = bitSign σ := by
        rw [hB, cubeAvg_const]
      have hP : (fun z : Fin k → Bool =>
          splitA (boolToSign (signedDictator σ (0 : Fin (k + 1)))) z +
          r * splitB (boolToSign (signedDictator σ (0 : Fin (k + 1)))) z) =
          fun _ => r * bitSign σ := by
        funext z; rw [hA, hB]; ring
      have hM : (fun z : Fin k → Bool =>
          splitA (boolToSign (signedDictator σ (0 : Fin (k + 1)))) z -
          r * splitB (boolToSign (signedDictator σ (0 : Fin (k + 1)))) z) =
          fun _ => -(r * bitSign σ) := by
        funext z; rw [hA, hB]; ring
      rw [havg, hd, hP, hM, recGain_const, recGain_const]
      simp [stepJ, bitSign_sq]
    | succ j' =>
      simp only [recGain]
      have hA : splitA (boolToSign (signedDictator σ j'.succ)) =
          boolToSign (signedDictator σ j') := by
        funext z; simp [splitA, boolToSign, signedDictator]
      have hB : splitB (boolToSign (signedDictator σ j'.succ)) =
          fun _ : Fin k → Bool => (0 : ℝ) := by
        funext z; simp [splitB, boolToSign, signedDictator]
      have hP : (fun z : Fin k → Bool =>
          splitA (boolToSign (signedDictator σ j'.succ)) z +
          r * splitB (boolToSign (signedDictator σ j'.succ)) z) =
          boolToSign (signedDictator σ j') := by
        funext z; rw [hA, hB]; ring
      have hM : (fun z : Fin k → Bool =>
          splitA (boolToSign (signedDictator σ j'.succ)) z -
          r * splitB (boolToSign (signedDictator σ j'.succ)) z) =
          boolToSign (signedDictator σ j') := by
        funext z; rw [hA, hB]; ring
      rw [hP, hM, hB, cubeAvg_zero, recGain_signedDictator r j' σ]
      simp [stepJ]

/-- C02: Exact sequential mean-squared error of any signed dictator `±X_j`. -/
theorem smse_dictator
    {n : ℕ} (j : Fin n) (σ : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    smse α (signedDictator σ j) = ((n : ℝ) - (1 - 2 * α) ^ 2) / 4 := by
  set r : ℝ := 1 - 2 * α
  have hr : |r| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hα : (1 - r) / 2 = α := by dsimp [r]; ring
  have h := sub_four_smse_eq_sq_mul_recGain (signedDictator σ j) hr
  rw [hα, recGain_signedDictator] at h
  linarith

private def lift1 {m : ℕ} (g : Bool → ℝ) : (Fin (m + 1) → Bool) → ℝ :=
  fun x => g (x 0)

private def lift2 {m : ℕ} (g : Bool → Bool → ℝ) : (Fin (m + 2) → Bool) → ℝ :=
  fun x => g (x 0) (x 1)

private def lift3 {m : ℕ} (g : Bool → Bool → Bool → ℝ) : (Fin (m + 3) → Bool) → ℝ :=
  fun x => g (x 0) (x 1) (x 2)

private theorem cubeAvg_lift1 {m : ℕ} (g : Bool → ℝ) :
    cubeAvg (lift1 (m := m) g) = (g true + g false) / 2 := by
  rw [cubeAvg_succ]
  simp only [lift1, Fin.cons_zero, cubeAvg_const]

private theorem cubeAvg_lift2 {m : ℕ} (g : Bool → Bool → ℝ) :
    cubeAvg (lift2 (m := m) g) = (g true true + g true false + g false true + g false false) / 4 := by
  rw [cubeAvg_succ]
  have h1 : (fun z : Fin (m + 1) → Bool => lift2 g (Fin.cons true z)) = lift1 (g true) := by
    funext z; rfl
  have h2 : (fun z : Fin (m + 1) → Bool => lift2 g (Fin.cons false z)) = lift1 (g false) := by
    funext z; rfl
  rw [h1, h2, cubeAvg_lift1, cubeAvg_lift1]
  ring

private theorem cubeAvg_lift3 {m : ℕ} (g : Bool → Bool → Bool → ℝ) :
    cubeAvg (lift3 (m := m) g) =
      (g true true true + g true true false + g true false true + g true false false +
       g false true true + g false true false + g false false true + g false false false) / 8 := by
  rw [cubeAvg_succ]
  have h1 : (fun z : Fin (m + 2) → Bool => lift3 g (Fin.cons true z)) = lift2 (g true) := by
    funext z; rfl
  have h2 : (fun z : Fin (m + 2) → Bool => lift3 g (Fin.cons false z)) = lift2 (g false) := by
    funext z; rfl
  rw [h1, h2, cubeAvg_lift2, cubeAvg_lift2]
  ring

private theorem recGain_lift1 {m : ℕ} (r : ℝ) (g : Bool → ℝ) :
    recGain r (lift1 (m := m) g) = stepJ ((g true + g false) / 2) ((g true - g false) / 2) := by
  simp only [recGain]
  have hA : splitA (lift1 (m := m) g) = fun _ => (g true + g false) / 2 := by
    funext z; rfl
  have hB : splitB (lift1 (m := m) g) = fun _ => (g true - g false) / 2 := by
    funext z; rfl
  have hP : (fun z : Fin m → Bool => splitA (lift1 g) z + r * splitB (lift1 g) z) =
      fun _ => (g true + g false) / 2 + r * ((g true - g false) / 2) := by
    funext z; rw [hA, hB]
  have hM : (fun z : Fin m → Bool => splitA (lift1 g) z - r * splitB (lift1 g) z) =
      fun _ => (g true + g false) / 2 - r * ((g true - g false) / 2) := by
    funext z; rw [hA, hB]
  rw [cubeAvg_lift1, hP, hM, hB, cubeAvg_const, recGain_const, recGain_const]
  ring

private theorem recGain_lift2 {m : ℕ} (r : ℝ) (g : Bool → Bool → ℝ) :
    recGain r (lift2 (m := m) g) =
      stepJ ((g true true + g true false + g false true + g false false) / 4)
            (((g true true - g false true) / 2 + (g true false - g false false) / 2) / 2) +
      (recGain r (lift1 (m := m) (fun b =>
          (g true b + g false b) / 2 + r * ((g true b - g false b) / 2))) +
       recGain r (lift1 (m := m) (fun b =>
          (g true b + g false b) / 2 - r * ((g true b - g false b) / 2)))) / 2 := by
  simp only [recGain]
  have hB : splitB (lift2 (m := m) g) = lift1 (fun b => (g true b - g false b) / 2) := by
    funext z; rfl
  have hP : (fun z : Fin (m + 1) → Bool => splitA (lift2 g) z + r * splitB (lift2 g) z) =
      lift1 (fun b => (g true b + g false b) / 2 + r * ((g true b - g false b) / 2)) := by
    funext z; rfl
  have hM : (fun z : Fin (m + 1) → Bool => splitA (lift2 g) z - r * splitB (lift2 g) z) =
      lift1 (fun b => (g true b + g false b) / 2 - r * ((g true b - g false b) / 2)) := by
    funext z; rfl
  rw [cubeAvg_lift2, hP, hM, hB, cubeAvg_lift1]

private theorem recGain_lift3 {m : ℕ} (r : ℝ) (g : Bool → Bool → Bool → ℝ) :
    recGain r (lift3 (m := m) g) =
      stepJ (cubeAvg (lift3 (m := m) g))
            (cubeAvg (lift2 (m := m) (fun b1 b2 => (g true b1 b2 - g false b1 b2) / 2))) +
      (recGain r (lift2 (m := m) (fun b1 b2 =>
          (g true b1 b2 + g false b1 b2) / 2 + r * ((g true b1 b2 - g false b1 b2) / 2))) +
       recGain r (lift2 (m := m) (fun b1 b2 =>
          (g true b1 b2 + g false b1 b2) / 2 - r * ((g true b1 b2 - g false b1 b2) / 2)))) / 2 := by
  simp only [recGain]
  have hB : splitB (lift3 (m := m) g) =
      lift2 (fun b1 b2 => (g true b1 b2 - g false b1 b2) / 2) := by
    funext z; rfl
  have hP : (fun z : Fin (m + 2) → Bool => splitA (lift3 g) z + r * splitB (lift3 g) z) =
      lift2 (fun b1 b2 => (g true b1 b2 + g false b1 b2) / 2 +
        r * ((g true b1 b2 - g false b1 b2) / 2)) := by
    funext z; rfl
  have hM : (fun z : Fin (m + 2) → Bool => splitA (lift3 g) z - r * splitB (lift3 g) z) =
      lift2 (fun b1 b2 => (g true b1 b2 + g false b1 b2) / 2 -
        r * ((g true b1 b2 - g false b1 b2) / 2)) := by
    funext z; rfl
  rw [hP, hM, hB]

theorem recGain_maj3 {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : |r| ≤ 1) :
    recGain r (boolToSign (maj3 hn)) =
      1 / 4 + 1 / (4 - r ^ 2) + (2 + r ^ 2 + r ^ 4) / 8 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let g : Bool → Bool → Bool → ℝ := fun b0 b1 b2 =>
    bitSign ((b0 && b1) || (b0 && b2) || (b1 && b2))
  have hlift : boolToSign (maj3 hn) = lift3 (m := m) g := by
    funext x
    simp only [boolToSign, maj3, lift3, g]
    rfl
  rw [hlift, recGain_lift3, cubeAvg_lift3, cubeAvg_lift2, recGain_lift2, recGain_lift2,
    recGain_lift1, recGain_lift1, recGain_lift1, recGain_lift1]
  simp only [g, bitSign, Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false,
    ↓reduceIte, Bool.false_eq_true]
  have hs0 : stepJ ((1 + 1 + 1 + -1 + 1 + -1 + -1 + -1) / 8)
      (((1 - 1) / 2 + (1 - -1) / 2 + (1 - -1) / 2 + (-1 - -1) / 2) / 4) = 1 / 4 := by
    unfold stepJ; norm_num
  have hs1p : stepJ (((1 + 1) / 2 + r * ((1 - 1) / 2) + ((1 + -1) / 2 + r * ((1 - -1) / 2)) +
      ((1 + -1) / 2 + r * ((1 - -1) / 2)) + ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 4)
      (((((1 + 1) / 2 + r * ((1 - 1) / 2)) - ((1 + -1) / 2 + r * ((1 - -1) / 2))) / 2 +
        (((1 + -1) / 2 + r * ((1 - -1) / 2)) - ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 2) / 2) =
      1 / (4 - r ^ 2) := by
    have hm : ((1 + 1) / 2 + r * ((1 - 1) / 2) + ((1 + -1) / 2 + r * ((1 - -1) / 2)) +
        ((1 + -1) / 2 + r * ((1 - -1) / 2)) + ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 4 = r / 2 := by ring
    have hd : ((((1 + 1) / 2 + r * ((1 - 1) / 2)) - ((1 + -1) / 2 + r * ((1 - -1) / 2))) / 2 +
        (((1 + -1) / 2 + r * ((1 - -1) / 2)) - ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 2) / 2 = 1 / 2 := by ring
    rw [hm, hd]; unfold stepJ
    have h4u : 4 - r ^ 2 ≠ 0 := by have := abs_le.mp hr; nlinarith
    have h1u4 : 1 - (r / 2) ^ 2 ≠ 0 := by have := abs_le.mp hr; nlinarith
    rw [div_eq_div_iff h1u4 h4u]; ring
  have hs1m : stepJ (((1 + 1) / 2 - r * ((1 - 1) / 2) + ((1 + -1) / 2 - r * ((1 - -1) / 2)) +
      ((1 + -1) / 2 - r * ((1 - -1) / 2)) + ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 4)
      (((((1 + 1) / 2 - r * ((1 - 1) / 2)) - ((1 + -1) / 2 - r * ((1 - -1) / 2))) / 2 +
        (((1 + -1) / 2 - r * ((1 - -1) / 2)) - ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 2) / 2) =
      1 / (4 - r ^ 2) := by
    have hm : ((1 + 1) / 2 - r * ((1 - 1) / 2) + ((1 + -1) / 2 - r * ((1 - -1) / 2)) +
        ((1 + -1) / 2 - r * ((1 - -1) / 2)) + ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 4 = -(r / 2) := by ring
    have hd : ((((1 + 1) / 2 - r * ((1 - 1) / 2)) - ((1 + -1) / 2 - r * ((1 - -1) / 2))) / 2 +
        (((1 + -1) / 2 - r * ((1 - -1) / 2)) - ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 2) / 2 = 1 / 2 := by ring
    rw [hm, hd]; unfold stepJ
    have h4u : 4 - r ^ 2 ≠ 0 := by have := abs_le.mp hr; nlinarith
    have h1u4 : 1 - (-(r / 2)) ^ 2 ≠ 0 := by have := abs_le.mp hr; nlinarith
    rw [div_eq_div_iff h1u4 h4u]; ring
  have hs2pp : stepJ
      ((((1 + 1) / 2 + r * ((1 - 1) / 2) + ((1 + -1) / 2 + r * ((1 - -1) / 2))) / 2 +
          r * (((1 + 1) / 2 + r * ((1 - 1) / 2) - ((1 + -1) / 2 + r * ((1 - -1) / 2))) / 2) +
        (((1 + -1) / 2 + r * ((1 - -1) / 2) + ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 2 +
          r * (((1 + -1) / 2 + r * ((1 - -1) / 2) - ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 2))) / 2)
      ((((1 + 1) / 2 + r * ((1 - 1) / 2) + ((1 + -1) / 2 + r * ((1 - -1) / 2))) / 2 +
          r * (((1 + 1) / 2 + r * ((1 - 1) / 2) - ((1 + -1) / 2 + r * ((1 - -1) / 2))) / 2) -
        (((1 + -1) / 2 + r * ((1 - -1) / 2) + ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 2 +
          r * (((1 + -1) / 2 + r * ((1 - -1) / 2) - ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 2))) / 2) =
      (1 - r ^ 2) / 4 := by
    have hm : (((1 + 1) / 2 + r * ((1 - 1) / 2) + ((1 + -1) / 2 + r * ((1 - -1) / 2))) / 2 +
          r * (((1 + 1) / 2 + r * ((1 - 1) / 2) - ((1 + -1) / 2 + r * ((1 - -1) / 2))) / 2) +
        (((1 + -1) / 2 + r * ((1 - -1) / 2) + ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 2 +
          r * (((1 + -1) / 2 + r * ((1 - -1) / 2) - ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 2))) / 2 = r := by ring
    have hd : (((1 + 1) / 2 + r * ((1 - 1) / 2) + ((1 + -1) / 2 + r * ((1 - -1) / 2))) / 2 +
          r * (((1 + 1) / 2 + r * ((1 - 1) / 2) - ((1 + -1) / 2 + r * ((1 - -1) / 2))) / 2) -
        (((1 + -1) / 2 + r * ((1 - -1) / 2) + ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 2 +
          r * (((1 + -1) / 2 + r * ((1 - -1) / 2) - ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 2))) / 2 = (1 - r ^ 2) / 2 := by ring
    rw [hm, hd]; unfold stepJ
    by_cases h1r : 1 - r ^ 2 = 0
    · rw [h1r]; norm_num
    · field_simp [h1r]; ring
  have hs2pm : stepJ
      ((((1 + 1) / 2 + r * ((1 - 1) / 2) + ((1 + -1) / 2 + r * ((1 - -1) / 2))) / 2 -
          r * (((1 + 1) / 2 + r * ((1 - 1) / 2) - ((1 + -1) / 2 + r * ((1 - -1) / 2))) / 2) +
        (((1 + -1) / 2 + r * ((1 - -1) / 2) + ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 2 -
          r * (((1 + -1) / 2 + r * ((1 - -1) / 2) - ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 2))) / 2)
      ((((1 + 1) / 2 + r * ((1 - 1) / 2) + ((1 + -1) / 2 + r * ((1 - -1) / 2))) / 2 -
          r * (((1 + 1) / 2 + r * ((1 - 1) / 2) - ((1 + -1) / 2 + r * ((1 - -1) / 2))) / 2) -
        (((1 + -1) / 2 + r * ((1 - -1) / 2) + ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 2 -
          r * (((1 + -1) / 2 + r * ((1 - -1) / 2) - ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 2))) / 2) =
      (1 + r ^ 2) ^ 2 / 4 := by
    have hm : (((1 + 1) / 2 + r * ((1 - 1) / 2) + ((1 + -1) / 2 + r * ((1 - -1) / 2))) / 2 -
          r * (((1 + 1) / 2 + r * ((1 - 1) / 2) - ((1 + -1) / 2 + r * ((1 - -1) / 2))) / 2) +
        (((1 + -1) / 2 + r * ((1 - -1) / 2) + ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 2 -
          r * (((1 + -1) / 2 + r * ((1 - -1) / 2) - ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 2))) / 2 = 0 := by ring
    have hd : (((1 + 1) / 2 + r * ((1 - 1) / 2) + ((1 + -1) / 2 + r * ((1 - -1) / 2))) / 2 -
          r * (((1 + 1) / 2 + r * ((1 - 1) / 2) - ((1 + -1) / 2 + r * ((1 - -1) / 2))) / 2) -
        (((1 + -1) / 2 + r * ((1 - -1) / 2) + ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 2 -
          r * (((1 + -1) / 2 + r * ((1 - -1) / 2) - ((-1 + -1) / 2 + r * ((-1 - -1) / 2))) / 2))) / 2 = (1 + r ^ 2) / 2 := by ring
    rw [hm, hd]; unfold stepJ; ring
  have hs2mp : stepJ
      ((((1 + 1) / 2 - r * ((1 - 1) / 2) + ((1 + -1) / 2 - r * ((1 - -1) / 2))) / 2 +
          r * (((1 + 1) / 2 - r * ((1 - 1) / 2) - ((1 + -1) / 2 - r * ((1 - -1) / 2))) / 2) +
        (((1 + -1) / 2 - r * ((1 - -1) / 2) + ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 2 +
          r * (((1 + -1) / 2 - r * ((1 - -1) / 2) - ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 2))) / 2)
      ((((1 + 1) / 2 - r * ((1 - 1) / 2) + ((1 + -1) / 2 - r * ((1 - -1) / 2))) / 2 +
          r * (((1 + 1) / 2 - r * ((1 - 1) / 2) - ((1 + -1) / 2 - r * ((1 - -1) / 2))) / 2) -
        (((1 + -1) / 2 - r * ((1 - -1) / 2) + ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 2 +
          r * (((1 + -1) / 2 - r * ((1 - -1) / 2) - ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 2))) / 2) =
      (1 + r ^ 2) ^ 2 / 4 := by
    have hm : (((1 + 1) / 2 - r * ((1 - 1) / 2) + ((1 + -1) / 2 - r * ((1 - -1) / 2))) / 2 +
          r * (((1 + 1) / 2 - r * ((1 - 1) / 2) - ((1 + -1) / 2 - r * ((1 - -1) / 2))) / 2) +
        (((1 + -1) / 2 - r * ((1 - -1) / 2) + ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 2 +
          r * (((1 + -1) / 2 - r * ((1 - -1) / 2) - ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 2))) / 2 = 0 := by ring
    have hd : (((1 + 1) / 2 - r * ((1 - 1) / 2) + ((1 + -1) / 2 - r * ((1 - -1) / 2))) / 2 +
          r * (((1 + 1) / 2 - r * ((1 - 1) / 2) - ((1 + -1) / 2 - r * ((1 - -1) / 2))) / 2) -
        (((1 + -1) / 2 - r * ((1 - -1) / 2) + ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 2 +
          r * (((1 + -1) / 2 - r * ((1 - -1) / 2) - ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 2))) / 2 = (1 + r ^ 2) / 2 := by ring
    rw [hm, hd]; unfold stepJ; ring
  have hs2mm : stepJ
      ((((1 + 1) / 2 - r * ((1 - 1) / 2) + ((1 + -1) / 2 - r * ((1 - -1) / 2))) / 2 -
          r * (((1 + 1) / 2 - r * ((1 - 1) / 2) - ((1 + -1) / 2 - r * ((1 - -1) / 2))) / 2) +
        (((1 + -1) / 2 - r * ((1 - -1) / 2) + ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 2 -
          r * (((1 + -1) / 2 - r * ((1 - -1) / 2) - ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 2))) / 2)
      ((((1 + 1) / 2 - r * ((1 - 1) / 2) + ((1 + -1) / 2 - r * ((1 - -1) / 2))) / 2 -
          r * (((1 + 1) / 2 - r * ((1 - 1) / 2) - ((1 + -1) / 2 - r * ((1 - -1) / 2))) / 2) -
        (((1 + -1) / 2 - r * ((1 - -1) / 2) + ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 2 -
          r * (((1 + -1) / 2 - r * ((1 - -1) / 2) - ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 2))) / 2) =
      (1 - r ^ 2) / 4 := by
    have hm : (((1 + 1) / 2 - r * ((1 - 1) / 2) + ((1 + -1) / 2 - r * ((1 - -1) / 2))) / 2 -
          r * (((1 + 1) / 2 - r * ((1 - 1) / 2) - ((1 + -1) / 2 - r * ((1 - -1) / 2))) / 2) +
        (((1 + -1) / 2 - r * ((1 - -1) / 2) + ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 2 -
          r * (((1 + -1) / 2 - r * ((1 - -1) / 2) - ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 2))) / 2 = -r := by ring
    have hd : (((1 + 1) / 2 - r * ((1 - 1) / 2) + ((1 + -1) / 2 - r * ((1 - -1) / 2))) / 2 -
          r * (((1 + 1) / 2 - r * ((1 - 1) / 2) - ((1 + -1) / 2 - r * ((1 - -1) / 2))) / 2) -
        (((1 + -1) / 2 - r * ((1 - -1) / 2) + ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 2 -
          r * (((1 + -1) / 2 - r * ((1 - -1) / 2) - ((-1 + -1) / 2 - r * ((-1 - -1) / 2))) / 2))) / 2 = (1 - r ^ 2) / 2 := by ring
    rw [hm, hd]; unfold stepJ
    by_cases h1r : 1 - r ^ 2 = 0
    · have h1nr : 1 - (-r) ^ 2 = 0 := by linarith
      rw [h1r, h1nr]; norm_num
    · have h1nr : 1 - (-r) ^ 2 ≠ 0 := by simpa using h1r
      field_simp [h1r, h1nr]; ring
  rw [hs0, hs1p, hs1m, hs2pp, hs2pm, hs2mp, hs2mm]
  ring

/-- C03: Exact sequential mean-squared error of three-bit majority `Maj_3` for `n ≥ 3`. -/
theorem smse_maj3
    {n : ℕ} (hn : 3 ≤ n) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let u : ℝ := (1 - 2 * α) ^ 2
    smse α (maj3 hn) =
      ((n : ℝ) - u * (1 / 4 + 1 / (4 - u) + (2 + u + u ^ 2) / 8)) / 4 := by
  intro u
  set r : ℝ := 1 - 2 * α
  have hr : |r| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hα : (1 - r) / 2 = α := by dsimp [r]; ring
  have h := sub_four_smse_eq_sq_mul_recGain (maj3 hn) hr
  rw [hα, recGain_maj3 hn hr] at h
  have hu : u = r ^ 2 := rfl
  have hu2 : u ^ 2 = r ^ 4 := by rw [hu]; ring
  rw [hu, hu2]
  linarith

/-! ### Coordinate-conditioning bound for `near_dictator_gain_bound` -/

theorem softJointProb_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {n : ℕ} {φ : (Fin n → Bool) → ℝ} (hφ : IsBoundedTable φ)
    (x y : Fin n → Bool) (b : Bool) :
    0 ≤ softJointProb α φ x y b := by
  unfold softJointProb
  apply mul_nonneg (jointProb_nonneg hα0 hα1 x y)
  have h1 : |bitSign b * φ x| ≤ 1 := by
    rw [abs_mul, bitSign_abs, one_mul]; exact hφ x
  have := (abs_le.mp h1).1
  linarith

theorem sum_softPrefixProb_eq_one (α : ℝ) {n : ℕ} (φ : (Fin n → Bool) → ℝ) (i : Fin n) :
    ∑ pre : Fin i.val → Bool, ∑ b : Bool, softPrefixProb α φ i pre b = 1 := by
  unfold softPrefixProb
  have hswap :
      (∑ pre : Fin i.val → Bool, ∑ b : Bool,
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          if ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
          then softJointProb α φ x y b else 0) =
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        ∑ pre : Fin i.val → Bool,
          if ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
          then ∑ b : Bool, softJointProb α φ x y b else 0 := by
    trans (∑ pre : Fin i.val → Bool, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ b : Bool,
      if ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
      then softJointProb α φ x y b else 0)
    · apply Finset.sum_congr rfl; intro pre _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro pre _
    split_ifs <;> simp
  rw [hswap]
  have hinner : ∀ (x y : Fin n → Bool),
      (∑ pre : Fin i.val → Bool,
        if ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
        then ∑ b : Bool, softJointProb α φ x y b else 0) = jointProb α x y := by
    intro x y
    let py : Fin i.val → Bool := fun j => y ⟨j.val, lt_trans j.isLt i.isLt⟩
    rw [Finset.sum_eq_single py]
    · simp only [py, implies_true, ↓reduceIte, Fintype.sum_bool, softJointProb, bitSign,
        Bool.false_eq_true]
      ring
    · intro pre _ hpre
      have hne : ¬ (∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j) :=
        fun h => hpre (funext fun j => (h j).symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  exact sum_jointProb_xy α

/-- The `i = j` step of `softGain` contributes at most `r²`. -/
theorem softGain_coord_term_le {n : ℕ} (j : Fin (n + 1)) {r : ℝ} (hr : |r| ≤ 1)
    {φ : (Fin (n + 1) → Bool) → ℝ} (hφ : IsBoundedTable φ) :
    (∑ pre : Fin j.val → Bool, ∑ b : Bool,
      (softPrefixDiff ((1 - r) / 2) φ j pre b) ^ 2 /
        softPrefixProb ((1 - r) / 2) φ j pre b) ≤ r ^ 2 := by
  set α : ℝ := (1 - r) / 2
  have hα0 : 0 ≤ α := by have := abs_le.mp hr; dsimp [α]; linarith
  have hα1 : α ≤ 1 := by have := abs_le.mp hr; dsimp [α]; linarith
  have hterm : ∀ (pre : Fin j.val → Bool) (b : Bool),
      (softPrefixDiff α φ j pre b) ^ 2 / softPrefixProb α φ j pre b ≤
        r ^ 2 * softPrefixProb α φ j pre b := by
    intro pre b
    have hdiff_bound : |softPrefixDiff α φ j pre b| ≤ |r| * softPrefixProb α φ j pre b := by
      unfold softPrefixDiff softPrefixProb
      have hmatch : ∀ (y0 : Bool) (w : Fin n → Bool),
          (∀ t : Fin j.val, (j.insertNth (α := fun _ => Bool) y0 w) ⟨t.val, lt_trans t.isLt j.isLt⟩ = pre t) ↔
          (∀ t : Fin j.val, w ⟨t.val, by omega⟩ = pre t) := by
        intro y0 w
        have heq : ∀ t : Fin j.val,
            (⟨t.val, lt_trans t.isLt j.isLt⟩ : Fin (n + 1)) = j.succAbove ⟨t.val, by omega⟩ := by
          intro t
          apply Fin.ext
          simp only [Fin.succAbove, Fin.castSucc_mk, Fin.lt_def]
          have ht : t.val < j.val := t.isLt
          simp [ht]
        constructor
        · intro h t
          have := h t
          rw [heq t, Fin.insertNth_apply_succAbove] at this
          exact this
        · intro h t
          rw [heq t, Fin.insertNth_apply_succAbove]
          exact h t
      have hinner_diff : ∀ x : Fin (n + 1) → Bool,
          (∑ y : Fin (n + 1) → Bool,
            if ∀ t : Fin j.val, y ⟨t.val, lt_trans t.isLt j.isLt⟩ = pre t
            then softJointProb α φ x y b * bitSign (y j) else 0) =
          r * bitSign (x j) *
            ∑ y : Fin (n + 1) → Bool,
              if ∀ t : Fin j.val, y ⟨t.val, lt_trans t.isLt j.isLt⟩ = pre t
              then softJointProb α φ x y b else 0 := by
        intro x
        rw [sum_cube_insertNth j, sum_cube_insertNth j]
        simp_rw [hmatch, Fin.insertNth_apply_same]
        have hx : x = j.insertNth (x j) (j.removeNth x) := (Fin.insertNth_self_removeNth j x).symm
        conv_lhs => rw [hx]
        conv_rhs => rw [hx]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro w _
        split_ifs with hm
        · unfold softJointProb jointProb
          rw [bscWeight_insertNth, bscWeight_insertNth]
          have h1 := bscBit_sum_y_sign α (x j)
          have h2 := bscBit_sum_y α (x j)
          have hr1 : 1 - 2 * α = r := by dsimp [α]; ring
          rw [hr1] at h1
          have hxj : (j.insertNth (x j) (j.removeNth x)) j = x j := Fin.insertNth_apply_same _ _ _
          rw [hxj]
          linear_combination
            ((1 / (2 : ℝ) ^ (n + 1)) * bscWeight α (j.removeNth x) w *
              ((1 + bitSign b * φ (j.insertNth (x j) (j.removeNth x))) / 2)) * h1 -
            (r * bitSign (x j) * (1 / (2 : ℝ) ^ (n + 1)) * bscWeight α (j.removeNth x) w *
              ((1 + bitSign b * φ (j.insertNth (x j) (j.removeNth x))) / 2)) * h2
        · ring
      simp_rw [hinner_diff]
      calc
        |∑ x : Fin (n + 1) → Bool, r * bitSign (x j) *
            ∑ y : Fin (n + 1) → Bool,
              if ∀ t : Fin j.val, y ⟨t.val, lt_trans t.isLt j.isLt⟩ = pre t
              then softJointProb α φ x y b else 0|
            ≤ ∑ x : Fin (n + 1) → Bool,
                |r * bitSign (x j) *
                  ∑ y : Fin (n + 1) → Bool,
                    if ∀ t : Fin j.val, y ⟨t.val, lt_trans t.isLt j.isLt⟩ = pre t
                    then softJointProb α φ x y b else 0| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : Fin (n + 1) → Bool,
              |r| *
                ∑ y : Fin (n + 1) → Bool,
                  if ∀ t : Fin j.val, y ⟨t.val, lt_trans t.isLt j.isLt⟩ = pre t
                  then softJointProb α φ x y b else 0 := by
              apply Finset.sum_congr rfl; intro x _
              have hs0 : 0 ≤ ∑ y : Fin (n + 1) → Bool,
                  if ∀ t : Fin j.val, y ⟨t.val, lt_trans t.isLt j.isLt⟩ = pre t
                  then softJointProb α φ x y b else 0 := by
                apply Finset.sum_nonneg; intro y _
                split_ifs
                · exact softJointProb_nonneg hα0 hα1 hφ x y b
                · exact le_rfl
              rw [abs_mul, abs_mul, bitSign_abs, mul_one, abs_of_nonneg hs0]
        _ = |r| * ∑ x : Fin (n + 1) → Bool, ∑ y : Fin (n + 1) → Bool,
              if ∀ t : Fin j.val, y ⟨t.val, lt_trans t.isLt j.isLt⟩ = pre t
              then softJointProb α φ x y b else 0 := by
              rw [← Finset.mul_sum]
    have hp0 : 0 ≤ softPrefixProb α φ j pre b := by
      unfold softPrefixProb
      apply Finset.sum_nonneg; intro x _
      apply Finset.sum_nonneg; intro y _
      split_ifs
      · exact softJointProb_nonneg hα0 hα1 hφ x y b
      · exact le_rfl
    rcases eq_or_lt_of_le hp0 with hpz | hppos
    · simp [← hpz]
    · rw [div_le_iff₀ hppos]
      have hsq : (softPrefixDiff α φ j pre b) ^ 2 ≤ (|r| * softPrefixProb α φ j pre b) ^ 2 := by
        have := sq_le_sq.mpr (show |softPrefixDiff α φ j pre b| ≤ |(|r| * softPrefixProb α φ j pre b)| by
          rw [abs_of_nonneg (mul_nonneg (abs_nonneg r) hp0)]; exact hdiff_bound)
        exact this
      have hsq' : (|r| * softPrefixProb α φ j pre b) ^ 2 =
          r ^ 2 * softPrefixProb α φ j pre b * softPrefixProb α φ j pre b := by
        rw [mul_pow, sq_abs]; ring
      linarith
  calc
    (∑ pre : Fin j.val → Bool, ∑ b : Bool,
      (softPrefixDiff α φ j pre b) ^ 2 / softPrefixProb α φ j pre b)
        ≤ ∑ pre : Fin j.val → Bool, ∑ b : Bool, r ^ 2 * softPrefixProb α φ j pre b := by
          apply Finset.sum_le_sum; intro pre _
          apply Finset.sum_le_sum; intro b _
          exact hterm pre b
    _ = r ^ 2 * ∑ pre : Fin j.val → Bool, ∑ b : Bool, softPrefixProb α φ j pre b := by
          simp_rw [← Finset.mul_sum]
    _ = r ^ 2 * 1 := by rw [sum_softPrefixProb_eq_one]
    _ = r ^ 2 := by ring

/-- Auxiliary partial prefix sums for fixed `x j = c`. -/
private noncomputable def condPrefixProb (α : ℝ) {n : ℕ} (φ : (Fin (n + 1) → Bool) → ℝ)
    (j : Fin (n + 1)) (c : Bool) (i : Fin (n + 1)) (pre : Fin i.val → Bool) (b : Bool) : ℝ :=
  ∑ z : Fin n → Bool, ∑ y : Fin (n + 1) → Bool,
    if ∀ t : Fin i.val, y ⟨t.val, lt_trans t.isLt i.isLt⟩ = pre t
    then softJointProb α φ (j.insertNth c z) y b
    else 0

private noncomputable def condPrefixDiff (α : ℝ) {n : ℕ} (φ : (Fin (n + 1) → Bool) → ℝ)
    (j : Fin (n + 1)) (c : Bool) (i : Fin (n + 1)) (pre : Fin i.val → Bool) (b : Bool) : ℝ :=
  ∑ z : Fin n → Bool, ∑ y : Fin (n + 1) → Bool,
    if ∀ t : Fin i.val, y ⟨t.val, lt_trans t.isLt i.isLt⟩ = pre t
    then softJointProb α φ (j.insertNth c z) y b * bitSign (y i)
    else 0

private theorem condPrefixProb_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {n : ℕ} {φ : (Fin (n + 1) → Bool) → ℝ} (hφ : IsBoundedTable φ)
    (j : Fin (n + 1)) (c : Bool) (i : Fin (n + 1)) (pre : Fin i.val → Bool) (b : Bool) :
    0 ≤ condPrefixProb α φ j c i pre b := by
  unfold condPrefixProb
  apply Finset.sum_nonneg; intro z _
  apply Finset.sum_nonneg; intro y _
  split_ifs
  · exact softJointProb_nonneg hα0 hα1 hφ _ _ _
  · exact le_rfl

private theorem abs_condPrefixDiff_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {n : ℕ} {φ : (Fin (n + 1) → Bool) → ℝ} (hφ : IsBoundedTable φ)
    (j : Fin (n + 1)) (c : Bool) (i : Fin (n + 1)) (pre : Fin i.val → Bool) (b : Bool) :
    |condPrefixDiff α φ j c i pre b| ≤ condPrefixProb α φ j c i pre b := by
  unfold condPrefixDiff condPrefixProb
  calc
    |∑ z : Fin n → Bool, ∑ y : Fin (n + 1) → Bool,
        if ∀ t : Fin i.val, y ⟨t.val, lt_trans t.isLt i.isLt⟩ = pre t
        then softJointProb α φ (j.insertNth c z) y b * bitSign (y i) else 0|
        ≤ ∑ z : Fin n → Bool, |∑ y : Fin (n + 1) → Bool,
            if ∀ t : Fin i.val, y ⟨t.val, lt_trans t.isLt i.isLt⟩ = pre t
            then softJointProb α φ (j.insertNth c z) y b * bitSign (y i) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z : Fin n → Bool, ∑ y : Fin (n + 1) → Bool,
          |if ∀ t : Fin i.val, y ⟨t.val, lt_trans t.isLt i.isLt⟩ = pre t
           then softJointProb α φ (j.insertNth c z) y b * bitSign (y i) else 0| :=
          Finset.sum_le_sum fun z _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z : Fin n → Bool, ∑ y : Fin (n + 1) → Bool,
          if ∀ t : Fin i.val, y ⟨t.val, lt_trans t.isLt i.isLt⟩ = pre t
          then softJointProb α φ (j.insertNth c z) y b else 0 := by
          apply Finset.sum_congr rfl; intro z _
          apply Finset.sum_congr rfl; intro y _
          split_ifs
          · rw [abs_mul, bitSign_abs, mul_one,
              abs_of_nonneg (softJointProb_nonneg hα0 hα1 hφ _ _ _)]
          · simp

private theorem condPrefix_lt_eq {α : ℝ} {n : ℕ} (φ : (Fin (n + 1) → Bool) → ℝ)
    (j : Fin (n + 1)) (c : Bool) (m : Fin n) (hm : m.val < j.val)
    (pre : Fin (j.succAbove m).val → Bool) (b : Bool) :
    let hval : (j.succAbove m).val = m.val := by
      simp [Fin.succAbove, Fin.lt_def, hm]
    let pre' : Fin m.val → Bool := fun t => pre ⟨t.val, by omega⟩
    condPrefixProb α φ j c (j.succAbove m) pre b =
      (1 / 2) * softPrefixProb α (restrictCoord j c φ) m pre' b ∧
    condPrefixDiff α φ j c (j.succAbove m) pre b =
      (1 / 2) * softPrefixDiff α (restrictCoord j c φ) m pre' b := by
  intro hval pre'
  have hidx : ∀ t : Fin (j.succAbove m).val,
      (⟨t.val, lt_trans t.isLt (j.succAbove m).isLt⟩ : Fin (n + 1)) =
      j.succAbove ⟨t.val, by omega⟩ := by
    intro t
    apply Fin.ext
    have ht : t.val < j.val := by omega
    simp [Fin.succAbove, Fin.lt_def, ht]
  have hmatch : ∀ (y0 : Bool) (w : Fin n → Bool),
      (∀ t : Fin (j.succAbove m).val,
        (j.insertNth (α := fun _ => Bool) y0 w) ⟨t.val, lt_trans t.isLt (j.succAbove m).isLt⟩ = pre t) ↔
      (∀ t : Fin m.val, w ⟨t.val, lt_trans t.isLt m.isLt⟩ = pre' t) := by
    intro y0 w
    constructor
    · intro h t
      have := h ⟨t.val, by omega⟩
      rw [hidx ⟨t.val, by omega⟩, Fin.insertNth_apply_succAbove] at this
      exact this
    · intro h t
      rw [hidx t, Fin.insertNth_apply_succAbove]
      exact h ⟨t.val, by omega⟩
  constructor
  · unfold condPrefixProb softPrefixProb
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _
    rw [sum_cube_insertNth j, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    simp_rw [hmatch]
    split_ifs with h
    · unfold softJointProb jointProb restrictCoord
      rw [bscWeight_insertNth, bscWeight_insertNth, pow_succ]
      have hsum := bscBit_sum_y α c
      linear_combination
        ((1 / (2 : ℝ) ^ n / 2) * bscWeight α z w * ((1 + bitSign b * φ (j.insertNth c z)) / 2)) *
          hsum
    · ring
  · unfold condPrefixDiff softPrefixDiff
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _
    rw [sum_cube_insertNth j, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    simp_rw [hmatch, Fin.insertNth_apply_succAbove]
    split_ifs with h
    · unfold softJointProb jointProb restrictCoord
      rw [bscWeight_insertNth, bscWeight_insertNth, pow_succ]
      have hsum := bscBit_sum_y α c
      linear_combination
        ((1 / (2 : ℝ) ^ n / 2) * bscWeight α z w *
          ((1 + bitSign b * φ (j.insertNth c z)) / 2) * bitSign (w m)) * hsum
    · ring

private theorem condPrefix_ge_eq {α : ℝ} {n : ℕ} (φ : (Fin (n + 1) → Bool) → ℝ)
    (j : Fin (n + 1)) (c : Bool) (m : Fin n) (hm : j.val ≤ m.val)
    (y0 : Bool) (pre' : Fin m.val → Bool) (b : Bool) :
    let hval : (j.succAbove m).val = m.val + 1 := by
      have hnot : ¬ m.castSucc < j := by simp [Fin.lt_def]; omega
      simp [Fin.succAbove, hnot]
    let jpre : Fin (m.val + 1) := ⟨j.val, by omega⟩
    let pre : Fin (j.succAbove m).val → Bool :=
      fun t => jpre.insertNth (α := fun _ => Bool) y0 pre' ⟨t.val, by omega⟩
    condPrefixProb α φ j c (j.succAbove m) pre b =
      (1 / 2) * bscBit α c y0 * softPrefixProb α (restrictCoord j c φ) m pre' b ∧
    condPrefixDiff α φ j c (j.succAbove m) pre b =
      (1 / 2) * bscBit α c y0 * softPrefixDiff α (restrictCoord j c φ) m pre' b := by
  intro hval jpre pre
  have hmatch : ∀ (y0' : Bool) (w : Fin n → Bool),
      (∀ t : Fin (j.succAbove m).val,
        (j.insertNth (α := fun _ => Bool) y0' w) ⟨t.val, lt_trans t.isLt (j.succAbove m).isLt⟩ = pre t) ↔
      (y0' = y0 ∧ ∀ t : Fin m.val, w ⟨t.val, lt_trans t.isLt m.isLt⟩ = pre' t) := by
    intro y0' w
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have hj := h ⟨j.val, by omega⟩
        have h1 : (⟨j.val, lt_trans (⟨j.val, by omega⟩ : Fin (j.succAbove m).val).isLt
            (j.succAbove m).isLt⟩ : Fin (n + 1)) = j := Fin.ext rfl
        have h2 : (⟨j.val, by omega⟩ : Fin (m.val + 1)) = jpre := Fin.ext rfl
        rw [h1, Fin.insertNth_apply_same] at hj
        dsimp [pre] at hj
        rw [h2, Fin.insertNth_apply_same] at hj
        exact hj
      · intro t
        let s : Fin (m.val + 1) := jpre.succAbove t
        have hs := h ⟨s.val, by omega⟩
        have hidx1 : (⟨s.val, lt_trans (⟨s.val, by omega⟩ : Fin (j.succAbove m).val).isLt
            (j.succAbove m).isLt⟩ : Fin (n + 1)) = j.succAbove ⟨t.val, lt_trans t.isLt m.isLt⟩ := by
          apply Fin.ext
          by_cases ht : t.val < j.val <;> simp [s, jpre, Fin.succAbove, Fin.lt_def, ht]
        rw [hidx1, Fin.insertNth_apply_succAbove] at hs
        dsimp only [pre, s] at hs
        rw [Fin.insertNth_apply_succAbove] at hs
        exact hs
    · rintro ⟨hy0, hw⟩ t
      subst hy0
      let t' : Fin (m.val + 1) := ⟨t.val, by omega⟩
      by_cases htj : t' = jpre
      · have htv : t.val = j.val := congrArg Fin.val htj
        have h1 : (⟨t.val, lt_trans t.isLt (j.succAbove m).isLt⟩ : Fin (n + 1)) = j :=
          Fin.ext htv
        have h2 : (⟨t.val, by omega⟩ : Fin (m.val + 1)) = jpre := htj
        rw [h1, Fin.insertNth_apply_same]
        dsimp [pre]
        rw [h2, Fin.insertNth_apply_same]
      · obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq htj
        have h1 : (⟨t.val, lt_trans t.isLt (j.succAbove m).isLt⟩ : Fin (n + 1)) =
            j.succAbove ⟨u.val, lt_trans u.isLt m.isLt⟩ := by
          apply Fin.ext
          have htv : t.val = (jpre.succAbove u).val := congrArg Fin.val hu.symm
          rw [htv]
          by_cases hu_lt : u.val < j.val <;> simp [jpre, Fin.succAbove, Fin.lt_def, hu_lt]
        rw [h1, Fin.insertNth_apply_succAbove]
        dsimp [pre]
        change w ⟨u.val, lt_trans u.isLt m.isLt⟩ = jpre.insertNth (α := fun _ => Bool) y0' pre' t'
        rw [← hu, Fin.insertNth_apply_succAbove]
        exact hw u
  constructor
  · unfold condPrefixProb softPrefixProb
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _
    rw [sum_cube_insertNth j, Finset.mul_sum]
    simp_rw [hmatch]
    have hkill :
        (∑ w : Fin n → Bool,
          if true = y0 ∧ ∀ t : Fin m.val, w ⟨t.val, lt_trans t.isLt m.isLt⟩ = pre' t
          then softJointProb α φ (j.insertNth c z) (j.insertNth true w) b else 0) +
        (∑ w : Fin n → Bool,
          if false = y0 ∧ ∀ t : Fin m.val, w ⟨t.val, lt_trans t.isLt m.isLt⟩ = pre' t
          then softJointProb α φ (j.insertNth c z) (j.insertNth false w) b else 0) =
        ∑ w : Fin n → Bool,
          if ∀ t : Fin m.val, w ⟨t.val, lt_trans t.isLt m.isLt⟩ = pre' t
          then softJointProb α φ (j.insertNth c z) (j.insertNth y0 w) b else 0 := by
      cases y0 <;> simp
    rw [hkill]
    apply Finset.sum_congr rfl; intro w _
    split_ifs
    · unfold softJointProb jointProb restrictCoord
      rw [bscWeight_insertNth, pow_succ]
      ring
    · ring
  · unfold condPrefixDiff softPrefixDiff
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _
    rw [sum_cube_insertNth j, Finset.mul_sum]
    simp_rw [hmatch, Fin.insertNth_apply_succAbove]
    have hkill :
        (∑ w : Fin n → Bool,
          if true = y0 ∧ ∀ t : Fin m.val, w ⟨t.val, lt_trans t.isLt m.isLt⟩ = pre' t
          then softJointProb α φ (j.insertNth c z) (j.insertNth true w) b * bitSign (w m) else 0) +
        (∑ w : Fin n → Bool,
          if false = y0 ∧ ∀ t : Fin m.val, w ⟨t.val, lt_trans t.isLt m.isLt⟩ = pre' t
          then softJointProb α φ (j.insertNth c z) (j.insertNth false w) b * bitSign (w m)
          else 0) =
        ∑ w : Fin n → Bool,
          if ∀ t : Fin m.val, w ⟨t.val, lt_trans t.isLt m.isLt⟩ = pre' t
          then softJointProb α φ (j.insertNth c z) (j.insertNth y0 w) b * bitSign (w m) else 0 := by
      cases y0 <;> simp
    rw [hkill]
    apply Finset.sum_congr rfl; intro w _
    split_ifs
    · unfold softJointProb jointProb restrictCoord
      rw [bscWeight_insertNth, pow_succ]
      ring
    · ring

/-- Coordinate-conditioning upper bound on `softGain` for an arbitrary coordinate `j`. -/
theorem softGain_le_add_restrict {n : ℕ} (j : Fin (n + 1)) {r : ℝ} (hr : |r| ≤ 1)
    {φ : (Fin (n + 1) → Bool) → ℝ} (hφ : IsBoundedTable φ) :
    softGain ((1 - r) / 2) φ ≤
      r ^ 2 +
        (softGain ((1 - r) / 2) (restrictCoord j true φ) +
         softGain ((1 - r) / 2) (restrictCoord j false φ)) / 2 := by
  set α : ℝ := (1 - r) / 2
  have hα0 : 0 ≤ α := by have := abs_le.mp hr; dsimp [α]; linarith
  have hα1 : α ≤ 1 := by have := abs_le.mp hr; dsimp [α]; linarith
  unfold softGain
  rw [Fin.sum_univ_succAbove _ j]
  have hhead := softGain_coord_term_le j hr hφ
  have hother :
      (∑ m : Fin n, ∑ pre : Fin (j.succAbove m).val → Bool, ∑ b : Bool,
        (softPrefixDiff α φ (j.succAbove m) pre b) ^ 2 /
          softPrefixProb α φ (j.succAbove m) pre b) ≤
      ((∑ m : Fin n, ∑ pre' : Fin m.val → Bool, ∑ b : Bool,
          (softPrefixDiff α (restrictCoord j true φ) m pre' b) ^ 2 /
            softPrefixProb α (restrictCoord j true φ) m pre' b) +
       (∑ m : Fin n, ∑ pre' : Fin m.val → Bool, ∑ b : Bool,
          (softPrefixDiff α (restrictCoord j false φ) m pre' b) ^ 2 /
            softPrefixProb α (restrictCoord j false φ) m pre' b)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_le_sum; intro m _
    -- Step 1: reveal x_j via perspective convexity
    have hrev :
        (∑ pre : Fin (j.succAbove m).val → Bool, ∑ b : Bool,
          (softPrefixDiff α φ (j.succAbove m) pre b) ^ 2 /
            softPrefixProb α φ (j.succAbove m) pre b) ≤
        (∑ pre : Fin (j.succAbove m).val → Bool, ∑ b : Bool,
          (condPrefixDiff α φ j true (j.succAbove m) pre b) ^ 2 /
            condPrefixProb α φ j true (j.succAbove m) pre b) +
        (∑ pre : Fin (j.succAbove m).val → Bool, ∑ b : Bool,
          (condPrefixDiff α φ j false (j.succAbove m) pre b) ^ 2 /
            condPrefixProb α φ j false (j.succAbove m) pre b) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro pre _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro b _
      have hp_split : softPrefixProb α φ (j.succAbove m) pre b =
          condPrefixProb α φ j true (j.succAbove m) pre b +
          condPrefixProb α φ j false (j.succAbove m) pre b := by
        unfold softPrefixProb condPrefixProb
        exact sum_cube_insertNth j _
      have hd_split : softPrefixDiff α φ (j.succAbove m) pre b =
          condPrefixDiff α φ j true (j.succAbove m) pre b +
          condPrefixDiff α φ j false (j.succAbove m) pre b := by
        unfold softPrefixDiff condPrefixDiff
        exact sum_cube_insertNth j _
      rw [hp_split, hd_split]
      exact quad_perspective_add
        (condPrefixProb_nonneg hα0 hα1 hφ j true (j.succAbove m) pre b)
        (condPrefixProb_nonneg hα0 hα1 hφ j false (j.succAbove m) pre b)
        (fun hz => by
          have := abs_condPrefixDiff_le hα0 hα1 hφ j true (j.succAbove m) pre b
          rw [hz] at this; exact abs_nonpos_iff.mp this)
        (fun hz => by
          have := abs_condPrefixDiff_le hα0 hα1 hφ j false (j.succAbove m) pre b
          rw [hz] at this; exact abs_nonpos_iff.mp this)
    -- Step 2: evaluate each fixed c ∈ {true, false} term
    have hcond_eq : ∀ c : Bool,
        (∑ pre : Fin (j.succAbove m).val → Bool, ∑ b : Bool,
          (condPrefixDiff α φ j c (j.succAbove m) pre b) ^ 2 /
            condPrefixProb α φ j c (j.succAbove m) pre b) =
        (1 / 2) * ∑ pre' : Fin m.val → Bool, ∑ b : Bool,
          (softPrefixDiff α (restrictCoord j c φ) m pre' b) ^ 2 /
            softPrefixProb α (restrictCoord j c φ) m pre' b := by
      intro c
      by_cases hm : m.val < j.val
      · have hval : (j.succAbove m).val = m.val := by simp [Fin.succAbove, Fin.lt_def, hm]
        let e : (Fin m.val → Bool) ≃ (Fin (j.succAbove m).val → Bool) :=
          Equiv.arrowCongr (finCongr hval.symm) (Equiv.refl Bool)
        rw [← Equiv.sum_comp e]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro pre' _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        have hpair := condPrefix_lt_eq (α := α) φ j c m hm (e pre') b
        have hpre' : (fun t : Fin m.val => e pre' ⟨t.val, by omega⟩) = pre' := by
          funext t; rfl
        rw [hpair.1, hpair.2, hpre']
        by_cases hp : softPrefixProb α (restrictCoord j c φ) m pre' b = 0
        · simp [hp]
        · field_simp [hp]
      · push Not at hm
        have hval : (j.succAbove m).val = m.val + 1 := by
          have hnot : ¬ m.castSucc < j := by simp [Fin.lt_def]; omega
          simp [Fin.succAbove, hnot]
        let jpre : Fin (m.val + 1) := ⟨j.val, by omega⟩
        let e1 : (Fin (m.val + 1) → Bool) ≃ (Fin (j.succAbove m).val → Bool) :=
          Equiv.arrowCongr (finCongr hval.symm) (Equiv.refl Bool)
        let e2 : Bool × (Fin m.val → Bool) ≃ (Fin (m.val + 1) → Bool) :=
          insertNthBoolEquiv jpre
        let e : Bool × (Fin m.val → Bool) ≃ (Fin (j.succAbove m).val → Bool) := e2.trans e1
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro pre' _
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        have hval_b : ∀ y0 : Bool,
            (condPrefixDiff α φ j c (j.succAbove m) (e (y0, pre')) b) ^ 2 /
              condPrefixProb α φ j c (j.succAbove m) (e (y0, pre')) b =
            (1 / 2) * bscBit α c y0 *
              ((softPrefixDiff α (restrictCoord j c φ) m pre' b) ^ 2 /
                softPrefixProb α (restrictCoord j c φ) m pre' b) := by
          intro y0
          have he_eq : e (y0, pre') =
              fun t : Fin (j.succAbove m).val => jpre.insertNth (α := fun _ => Bool) y0 pre' ⟨t.val, by omega⟩ := by
            funext t; rfl
          have hpair := condPrefix_ge_eq (α := α) φ j c m hm y0 pre' b
          rw [he_eq, hpair.1, hpair.2]
          by_cases hw : bscBit α c y0 = 0
          · simp [hw]
          · by_cases hp : softPrefixProb α (restrictCoord j c φ) m pre' b = 0
            · simp [hp]
            · field_simp [hw, hp]
        simp_rw [hval_b, Fintype.sum_bool]
        have hsum := bscBit_sum_y α c
        linear_combination
          ((1 / 2) * ((softPrefixDiff α (restrictCoord j c φ) m pre' b) ^ 2 /
            softPrefixProb α (restrictCoord j c φ) m pre' b)) * hsum
    rw [hcond_eq true, hcond_eq false] at hrev
    linarith
  linarith

theorem recGain_le_one_add_restrict {n : ℕ} (j : Fin (n + 1)) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) {φ : (Fin (n + 1) → Bool) → ℝ} (hφ : IsBoundedTable φ) :
    recGain s φ ≤
      1 + (recGain s (restrictCoord j true φ) + recGain s (restrictCoord j false φ)) / 2 := by
  have hs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, hs1⟩
  have h1 := softGain_le_add_restrict j hs hφ
  have hφt : IsBoundedTable (restrictCoord j true φ) := fun z => hφ (j.insertNth true z)
  have hφf : IsBoundedTable (restrictCoord j false φ) := fun z => hφ (j.insertNth false z)
  rw [softGain_eq_sq_mul_recGain hs hφ, softGain_eq_sq_mul_recGain hs hφt,
    softGain_eq_sq_mul_recGain hs hφf] at h1
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs0
  nlinarith

end WeinbergerShayevitzQuadraticLoss
