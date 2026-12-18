/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Challenge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sanity Tests and Premise/Binder Checks

Covers affirmative and negative tests for all 21 specification definitions in
`Challenge.lean` (42 tests) and 10 premise/binder checks for C01–C10: 8 full
hypothesis-satisfiability witnesses (C01–C07, C09), an outer-premise witness for
C08 (`high_noise_stability_nonvacuous`, witnessing `ε > 0` without testing the
inner correlation or gain premises), and a binder-inhabitation check for C10
(`no_simultaneous_asymptotic_optimum_nonvacuous`, constructing an input sequence
without applying the headline theorem).
-/

@[expose] public section

namespace WeinbergerShayevitzQuadraticLoss.Sanity

open scoped BigOperators
open WeinbergerShayevitzQuadraticLoss

private lemma sum_fin1_bool (g : (Fin 1 → Bool) → ℝ) :
    ∑ x : Fin 1 → Bool, g x = g (fun _ => true) + g (fun _ => false) := by
  have heq : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => true, fun _ => false} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hx : x 0
    · exact Or.inr (funext fun i => by fin_cases i; exact hx)
    · exact Or.inl (funext fun i => by fin_cases i; exact hx)
  rw [heq, Finset.sum_pair]
  intro h
  have := congrFun h 0
  simp at this

private lemma sum_fin0_bool (g : (Fin 0 → Bool) → ℝ) :
    ∑ x : Fin 0 → Bool, g x = g Fin.elim0 := by
  have heq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i; exact Fin.elim0 i
  rw [heq, Finset.sum_singleton]

def id1 : (Fin 1 → Bool) → Bool := fun x => x 0

def constTrue1 : (Fin 1 → Bool) → Bool := fun _ => true

/-! ### Definition Tests (Affirmative and Negative for All 21 Specification Definitions) -/

theorem bitVal_pos : bitVal true = 1 := by simp [bitVal]

theorem bitVal_neg : bitVal false ≠ 1 := by simp [bitVal]

theorem bitSign_pos : bitSign true = 1 := by simp [bitSign]

theorem bitSign_neg : bitSign false ≠ 1 := by simp [bitSign]; norm_num

theorem bscWeight_pos :
    bscWeight (1 / 4 : ℝ) (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) = 3 / 4 := by
  simp [bscWeight]; norm_num

theorem bscWeight_neg :
    bscWeight (1 / 4 : ℝ) (fun _ : Fin 1 => true) (fun _ : Fin 1 => false) ≠ 3 / 4 := by
  simp [bscWeight]; norm_num

theorem jointProb_pos :
    jointProb (1 / 4 : ℝ) (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) = 3 / 8 := by
  simp [jointProb, bscWeight]; norm_num

theorem jointProb_neg :
    jointProb (1 / 4 : ℝ) (fun _ : Fin 1 => true) (fun _ : Fin 1 => false) ≠ 3 / 8 := by
  simp [jointProb, bscWeight]; norm_num

theorem prefixAdviceProb_pos :
    prefixAdviceProb (1 / 4 : ℝ) id1 0 Fin.elim0 true = 1 / 2 := by
  unfold prefixAdviceProb
  rw [sum_fin1_bool]
  simp only [sum_fin1_bool, id1, jointProb, bscWeight, Fin.prod_univ_one]
  norm_num

theorem prefixAdviceProb_neg :
    prefixAdviceProb (1 / 4 : ℝ) constTrue1 0 Fin.elim0 false ≠ 1 / 2 := by
  unfold prefixAdviceProb
  rw [sum_fin1_bool]
  simp [constTrue1]

theorem prefixAdviceNextOneProb_pos :
    prefixAdviceNextOneProb (1 / 4 : ℝ) id1 0 Fin.elim0 true = 3 / 8 := by
  unfold prefixAdviceNextOneProb
  rw [sum_fin1_bool]
  simp only [sum_fin1_bool, id1, jointProb, bscWeight, Fin.prod_univ_one]
  norm_num

theorem prefixAdviceNextOneProb_neg :
    prefixAdviceNextOneProb (1 / 4 : ℝ) id1 0 Fin.elim0 false ≠ 3 / 8 := by
  unfold prefixAdviceNextOneProb
  rw [sum_fin1_bool]
  simp only [sum_fin1_bool, id1, jointProb, bscWeight, Fin.prod_univ_one]
  norm_num

theorem bayesPredictor_pos :
    bayesPredictor (1 / 4 : ℝ) id1 0 Fin.elim0 true = 3 / 4 := by
  unfold bayesPredictor
  rw [prefixAdviceNextOneProb_pos, prefixAdviceProb_pos]
  norm_num

theorem bayesPredictor_neg :
    bayesPredictor (1 / 4 : ℝ) id1 0 Fin.elim0 false ≠ 3 / 4 := by
  unfold bayesPredictor
  have h1 : prefixAdviceNextOneProb (1 / 4 : ℝ) id1 0 Fin.elim0 false = 1 / 8 := by
    unfold prefixAdviceNextOneProb
    rw [sum_fin1_bool]
    simp only [sum_fin1_bool, id1, jointProb, bscWeight, Fin.prod_univ_one]
    norm_num
  have h2 : prefixAdviceProb (1 / 4 : ℝ) id1 0 Fin.elim0 false = 1 / 2 := by
    unfold prefixAdviceProb
    rw [sum_fin1_bool]
    simp only [sum_fin1_bool, id1, jointProb, bscWeight, Fin.prod_univ_one]
    norm_num
  rw [h1, h2]
  norm_num

theorem seqPredError_pos :
    seqPredError (1 / 4 : ℝ) id1 (fun _ _ _ => (1 / 2 : ℝ)) = 1 / 4 := by
  unfold seqPredError
  rw [Fin.sum_univ_one, sum_fin1_bool]
  simp only [sum_fin1_bool, jointProb, bscWeight, Fin.prod_univ_one, bitVal]
  norm_num

theorem seqPredError_neg :
    seqPredError (1 / 4 : ℝ) id1 (fun _ _ _ => (0 : ℝ)) ≠ 1 / 4 := by
  unfold seqPredError
  rw [Fin.sum_univ_one, sum_fin1_bool]
  simp only [sum_fin1_bool, jointProb, bscWeight, Fin.prod_univ_one, bitVal]
  norm_num

private lemma smse_id1_quarter : smse (1 / 4 : ℝ) id1 = 3 / 16 := by
  unfold smse seqPredError
  rw [Fin.sum_univ_one, sum_fin1_bool]
  simp only [sum_fin1_bool, jointProb, bscWeight, Fin.prod_univ_one, bitVal, id1]
  have h0 : (fun j : Fin (0 : Fin 1).val => (fun _ : Fin 1 => true) ⟨j.val, lt_trans j.isLt (0 : Fin 1).isLt⟩) =
      Fin.elim0 := funext fun j => Fin.elim0 j
  have h1 : (fun j : Fin (0 : Fin 1).val => (fun _ : Fin 1 => false) ⟨j.val, lt_trans j.isLt (0 : Fin 1).isLt⟩) =
      Fin.elim0 := funext fun j => Fin.elim0 j
  have hb_t : bayesPredictor (1 / 4 : ℝ) id1 0 Fin.elim0 true = 3 / 4 := bayesPredictor_pos
  have hb_f : bayesPredictor (1 / 4 : ℝ) id1 0 Fin.elim0 false = 1 / 4 := by
    unfold bayesPredictor
    have ha : prefixAdviceNextOneProb (1 / 4 : ℝ) id1 0 Fin.elim0 false = 1 / 8 := by
      unfold prefixAdviceNextOneProb; rw [sum_fin1_bool]
      simp only [sum_fin1_bool, id1, jointProb, bscWeight, Fin.prod_univ_one]; norm_num
    have hb : prefixAdviceProb (1 / 4 : ℝ) id1 0 Fin.elim0 false = 1 / 2 := by
      unfold prefixAdviceProb; rw [sum_fin1_bool]
      simp only [sum_fin1_bool, id1, jointProb, bscWeight, Fin.prod_univ_one]; norm_num
    rw [ha, hb]; norm_num
  rw [h0, h1, hb_t, hb_f]
  norm_num

theorem smse_pos : smse (1 / 4 : ℝ) id1 = 3 / 16 := smse_id1_quarter

theorem smse_neg : smse (1 / 4 : ℝ) constTrue1 ≠ 3 / 16 := by
  have hc : smse (1 / 4 : ℝ) constTrue1 = 1 / 4 := by
    unfold smse seqPredError
    rw [Fin.sum_univ_one, sum_fin1_bool]
    simp only [sum_fin1_bool, jointProb, bscWeight, Fin.prod_univ_one, bitVal, constTrue1]
    have h0 : (fun j : Fin (0 : Fin 1).val => (fun _ : Fin 1 => true) ⟨j.val, lt_trans j.isLt (0 : Fin 1).isLt⟩) =
        Fin.elim0 := funext fun j => Fin.elim0 j
    have h1 : (fun j : Fin (0 : Fin 1).val => (fun _ : Fin 1 => false) ⟨j.val, lt_trans j.isLt (0 : Fin 1).isLt⟩) =
        Fin.elim0 := funext fun j => Fin.elim0 j
    have hbt : bayesPredictor (1 / 4 : ℝ) constTrue1 0 Fin.elim0 true = 1 / 2 := by
      unfold bayesPredictor
      have ha : prefixAdviceNextOneProb (1 / 4 : ℝ) constTrue1 0 Fin.elim0 true = 1 / 2 := by
        unfold prefixAdviceNextOneProb; rw [sum_fin1_bool]
        simp only [sum_fin1_bool, constTrue1, jointProb, bscWeight, Fin.prod_univ_one]; norm_num
      have hb : prefixAdviceProb (1 / 4 : ℝ) constTrue1 0 Fin.elim0 true = 1 := by
        unfold prefixAdviceProb; rw [sum_fin1_bool]
        simp only [sum_fin1_bool, constTrue1, jointProb, bscWeight, Fin.prod_univ_one]; norm_num
      rw [ha, hb]; norm_num
    rw [h0, h1, hbt]
    norm_num
  rw [hc]; norm_num

theorem minSmse_pos : minSmse (1 / 4 : ℝ) 0 = 0 := by
  unfold minSmse
  have himg : (Finset.univ.image (fun g : (Fin 0 → Bool) → Bool => smse (1 / 4 : ℝ) g)) = {0} := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨g, rfl⟩; simp [smse, seqPredError]
    · rintro rfl; exact ⟨fun _ => false, by simp [smse, seqPredError]⟩
  simp only [himg, Finset.min'_singleton]

private lemma minSmse_one_le : minSmse (1 / 4 : ℝ) 1 ≤ 3 / 16 := by
  unfold minSmse
  rw [← smse_id1_quarter]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ id1))

theorem minSmse_neg : minSmse (1 / 4 : ℝ) 1 ≠ 1 / 4 := by
  linarith [minSmse_one_le]

theorem smseRegret_pos : smseRegret (1 / 4 : ℝ) (fun _ : Fin 0 → Bool => true) = 0 := by
  unfold smseRegret
  rw [minSmse_pos]
  simp [smse, seqPredError]

theorem smseRegret_neg : smseRegret (1 / 4 : ℝ) constTrue1 ≠ 0 := by
  unfold smseRegret
  have hmin : minSmse (1 / 4 : ℝ) 1 ≤ 3 / 16 := minSmse_one_le
  have hc : smse (1 / 4 : ℝ) constTrue1 = 1 / 4 := by
    unfold smse seqPredError
    rw [Fin.sum_univ_one, sum_fin1_bool]
    simp only [sum_fin1_bool, jointProb, bscWeight, Fin.prod_univ_one, bitVal, constTrue1]
    have h0 : (fun j : Fin (0 : Fin 1).val => (fun _ : Fin 1 => true) ⟨j.val, lt_trans j.isLt (0 : Fin 1).isLt⟩) =
        Fin.elim0 := funext fun j => Fin.elim0 j
    have h1 : (fun j : Fin (0 : Fin 1).val => (fun _ : Fin 1 => false) ⟨j.val, lt_trans j.isLt (0 : Fin 1).isLt⟩) =
        Fin.elim0 := funext fun j => Fin.elim0 j
    have hbt : bayesPredictor (1 / 4 : ℝ) constTrue1 0 Fin.elim0 true = 1 / 2 := by
      unfold bayesPredictor
      have ha : prefixAdviceNextOneProb (1 / 4 : ℝ) constTrue1 0 Fin.elim0 true = 1 / 2 := by
        unfold prefixAdviceNextOneProb; rw [sum_fin1_bool]
        simp only [sum_fin1_bool, constTrue1, jointProb, bscWeight, Fin.prod_univ_one]; norm_num
      have hb : prefixAdviceProb (1 / 4 : ℝ) constTrue1 0 Fin.elim0 true = 1 := by
        unfold prefixAdviceProb; rw [sum_fin1_bool]
        simp only [sum_fin1_bool, constTrue1, jointProb, bscWeight, Fin.prod_univ_one]; norm_num
      rw [ha, hb]; norm_num
    rw [h0, h1, hbt]; norm_num
  linarith

theorem boolToSign_pos : boolToSign id1 (fun _ => true) = 1 := by
  simp [boolToSign, id1, bitSign]

theorem boolToSign_neg : boolToSign id1 (fun _ => false) ≠ 1 := by
  simp [boolToSign, id1, bitSign]; norm_num

theorem signedDictator_pos : signedDictator true (0 : Fin 1) (fun _ => true) = true := by
  simp [signedDictator]

theorem signedDictator_neg : signedDictator false (0 : Fin 1) (fun _ => true) ≠ true := by
  simp [signedDictator]

theorem maj3_pos : maj3 (n := 3) (by decide) (fun i => i.val ≠ 2) = true := by
  simp [maj3]

theorem maj3_neg : maj3 (n := 3) (by decide) (fun i => i.val = 0) ≠ true := by
  simp [maj3]

theorem cubeAvg_pos : cubeAvg (boolToSign id1) = 0 := by
  unfold cubeAvg
  rw [sum_fin1_bool]
  simp [boolToSign, id1, bitSign]

theorem cubeAvg_neg : cubeAvg (boolToSign constTrue1) ≠ 0 := by
  unfold cubeAvg
  rw [sum_fin1_bool]
  simp [boolToSign, constTrue1, bitSign]

theorem deg1Coeff_pos : deg1Coeff (boolToSign id1) 0 = 1 := by
  unfold deg1Coeff cubeAvg
  rw [sum_fin1_bool]
  simp [boolToSign, id1, bitSign]
  norm_num

theorem deg1Coeff_neg : deg1Coeff (boolToSign constTrue1) 0 ≠ 1 := by
  unfold deg1Coeff cubeAvg
  rw [sum_fin1_bool]
  simp [boolToSign, constTrue1, bitSign]

theorem deg1Weight_pos : deg1Weight (boolToSign id1) = 1 := by
  unfold deg1Weight
  rw [Fin.sum_univ_one, deg1Coeff_pos]
  norm_num

theorem deg1Weight_neg : deg1Weight (boolToSign constTrue1) ≠ 1 := by
  unfold deg1Weight
  rw [Fin.sum_univ_one]
  have hc : deg1Coeff (boolToSign constTrue1) 0 = 0 := by
    unfold deg1Coeff cubeAvg; rw [sum_fin1_bool]; simp [boolToSign, constTrue1, bitSign]
  rw [hc]; norm_num

theorem boolVar_pos : boolVar id1 = 1 := by
  unfold boolVar
  rw [cubeAvg_pos]
  norm_num

theorem boolVar_neg : boolVar constTrue1 ≠ 1 := by
  unfold boolVar
  have hc : cubeAvg (boolToSign constTrue1) = 1 := by
    unfold cubeAvg; rw [sum_fin1_bool]; simp [boolToSign, constTrue1, bitSign]; norm_num
  rw [hc]; norm_num

theorem highDegWeight_pos : highDegWeight id1 = 0 := by
  unfold highDegWeight
  rw [boolVar_pos, deg1Weight_pos]
  norm_num

theorem highDegWeight_neg :
    highDegWeight (fun x : Fin 2 → Bool => x 0 != x 1) ≠ 0 := by
  have hv : boolVar (fun x : Fin 2 → Bool => x 0 != x 1) = 1 := by
    unfold boolVar cubeAvg
    let e : Bool × Bool ≃ (Fin 2 → Bool) :=
      { toFun := fun p i => if i = 0 then p.1 else p.2
        invFun := fun x => (x 0, x 1)
        left_inv := fun p => by simp
        right_inv := fun x => by funext i; fin_cases i <;> simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp [e, boolToSign, bitSign]
  have hw : deg1Weight (boolToSign (fun x : Fin 2 → Bool => x 0 != x 1)) = 0 := by
    let e : Bool × Bool ≃ (Fin 2 → Bool) :=
      { toFun := fun p i => if i = 0 then p.1 else p.2
        invFun := fun x => (x 0, x 1)
        left_inv := fun p => by simp
        right_inv := fun x => by funext i; fin_cases i <;> simp }
    unfold deg1Weight deg1Coeff cubeAvg
    rw [Fin.sum_univ_two]
    have h0 : ∑ x : Fin 2 → Bool, boolToSign (fun x => x 0 != x 1) x * bitSign (x 0) = 0 := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp [e, boolToSign, bitSign]
    have h1 : ∑ x : Fin 2 → Bool, boolToSign (fun x => x 0 != x 1) x * bitSign (x 1) = 0 := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp [e, boolToSign, bitSign]
    rw [h0, h1]; norm_num
  unfold highDegWeight
  rw [hv, hw]; norm_num

theorem disagreementProb_pos : disagreementProb id1 id1 = 0 := by
  unfold disagreementProb cubeAvg
  simp

theorem disagreementProb_neg : disagreementProb id1 constTrue1 ≠ 0 := by
  unfold disagreementProb cubeAvg
  rw [sum_fin1_bool]
  simp [id1, constTrue1]

theorem normGain_pos : normGain (1 / 2 : ℝ) id1 = 1 := by
  unfold normGain
  have h1 : (1 - (1 / 2 : ℝ)) / 2 = 1 / 4 := by norm_num
  rw [h1, smse_id1_quarter]
  norm_num

theorem normGain_neg : normGain (1 / 2 : ℝ) constTrue1 ≠ 1 := by
  unfold normGain
  have h1 : (1 - (1 / 2 : ℝ)) / 2 = 1 / 4 := by norm_num
  rw [h1]
  have hc : smse (1 / 4 : ℝ) constTrue1 = 1 / 4 := by
    unfold smse seqPredError
    rw [Fin.sum_univ_one, sum_fin1_bool]
    simp only [sum_fin1_bool, jointProb, bscWeight, Fin.prod_univ_one, bitVal, constTrue1]
    have h0 : (fun j : Fin (0 : Fin 1).val => (fun _ : Fin 1 => true) ⟨j.val, lt_trans j.isLt (0 : Fin 1).isLt⟩) =
        Fin.elim0 := funext fun j => Fin.elim0 j
    have h1' : (fun j : Fin (0 : Fin 1).val => (fun _ : Fin 1 => false) ⟨j.val, lt_trans j.isLt (0 : Fin 1).isLt⟩) =
        Fin.elim0 := funext fun j => Fin.elim0 j
    have hbt : bayesPredictor (1 / 4 : ℝ) constTrue1 0 Fin.elim0 true = 1 / 2 := by
      unfold bayesPredictor
      have ha : prefixAdviceNextOneProb (1 / 4 : ℝ) constTrue1 0 Fin.elim0 true = 1 / 2 := by
        unfold prefixAdviceNextOneProb; rw [sum_fin1_bool]
        simp only [sum_fin1_bool, constTrue1, jointProb, bscWeight, Fin.prod_univ_one]; norm_num
      have hb : prefixAdviceProb (1 / 4 : ℝ) constTrue1 0 Fin.elim0 true = 1 := by
        unfold prefixAdviceProb; rw [sum_fin1_bool]
        simp only [sum_fin1_bool, constTrue1, jointProb, bscWeight, Fin.prod_univ_one]; norm_num
      rw [ha, hb]; norm_num
    rw [h0, h1', hbt]; norm_num
  rw [hc]; norm_num

/-! ### Premise and Binder-Inhabitation Checks for Compared Theorems (C01–C10) -/

theorem smse_bayes_optimal_and_var_form_nonvacuous :
    ∃ (n : ℕ) (α : ℝ) (_ : 0 ≤ α) (_ : α ≤ 1) (_ : (Fin n → Bool) → Bool), True :=
  ⟨1, 1 / 4, by norm_num, by norm_num, id1, trivial⟩

theorem smse_dictator_nonvacuous :
    ∃ (n : ℕ) (_ : Fin n) (_ : Bool) (α : ℝ) (_ : 0 ≤ α) (_ : α ≤ 1), True :=
  ⟨1, 0, true, 1 / 4, by norm_num, by norm_num, trivial⟩

theorem smse_maj3_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n) (α : ℝ) (_ : 0 ≤ α) (_ : α ≤ 1), True :=
  ⟨3, by decide, 1 / 40, by norm_num, by norm_num, trivial⟩

theorem gain_le_two_sqrt_var_nonvacuous :
    ∃ (n : ℕ) (_ : (Fin n → Bool) → Bool) (r : ℝ) (_ : 0 < r) (_ : r ≤ 1), True :=
  ⟨1, id1, 1 / 2, by norm_num, by norm_num, trivial⟩

theorem gain_high_noise_bound_nonvacuous :
    ∃ (n : ℕ) (f : (Fin n → Bool) → Bool) (r t : ℝ)
      (_ : 0 < r) (_ : r ≤ 1) (_ : 0 < t) (_ : 2 * t < boolVar f), True :=
  ⟨1, id1, 1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num,
    by rw [boolVar_pos]; norm_num, trivial⟩

theorem dictator_disagreement_bound_nonvacuous :
    ∃ (n : ℕ) (f : (Fin n → Bool) → Bool) (_ : 0 < deg1Weight (boolToSign f)), True :=
  ⟨1, id1, by rw [deg1Weight_pos]; norm_num, trivial⟩

theorem near_dictator_gain_bound_nonvacuous :
    ∃ (n : ℕ) (_ : (Fin n → Bool) → Bool) (_ : Bool) (_ : Fin n)
      (s : ℝ) (_ : 0 < s) (_ : s ≤ 1), True :=
  ⟨1, id1, true, 0, 19 / 20, by norm_num, by norm_num, trivial⟩

theorem high_noise_stability_nonvacuous :
    ∃ (ε : ℝ) (_ : 0 < ε), True :=
  ⟨1 / 100, by norm_num, trivial⟩

theorem two_noise_regret_lower_bound_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n) (_ : (Fin n → Bool) → Bool) (r s : ℝ)
      (_ : 0 < r) (_ : r ≤ 1 / (10 : ℝ) ^ 40)
      (_ : 0 < s) (_ : s ≤ 1) (_ : (9 : ℝ) / 10 ≤ s ^ 2), True :=
  ⟨3, by decide, maj3 (by decide), 1 / (10 : ℝ) ^ 40, 19 / 20,
    by positivity, le_rfl, by norm_num, by norm_num, by norm_num, trivial⟩

theorem no_simultaneous_asymptotic_optimum_nonvacuous :
    ∃ (_ : (n : ℕ) → (Fin n → Bool) → Bool), True :=
  ⟨fun _ _ => false, trivial⟩

end WeinbergerShayevitzQuadraticLoss.Sanity
