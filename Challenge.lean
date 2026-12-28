/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Palomar Challenge: No Simultaneous Asymptotic Optimum for Sequential Quadratic Prediction

Definitions verbatim as in `WeinbergerShayevitzQuadraticLoss/Defs.lean`; ten compared
theorems matched by `Solution.lean` via `comparator.json`.

All ten compared theorems are proved unconditionally in pure-kernel Lean 4 with zero
external hypotheses (`0 sorry` outside `Challenge.lean`, `0 native_decide`, standard
axioms `{propext, Classical.choice, Quot.sound}` only):
1. `smse_bayes_optimal_and_var_form`: exact equivalence of `M_α(f) = ∑ E[(Y_i - Q_i)²]`
   with `∑ E[Q_i (1 - Q_i)]` and Bayes optimality over all sequential predictors `q`;
2. `smse_dictator`: exact SMSE `(n - (1 - 2α)²)/4` for every signed dictator `±X_j`;
3. `smse_maj3`: exact SMSE for 3-bit majority `Maj_3` for every `n ≥ 3`;
4. `gain_le_two_sqrt_var` gives the dimension-free variance cap `g_r(f) ≤ 2 √v` for `0 < r ≤ 1`.
5. For `0 < r ≤ 1`, `t > 0` and `2t < v`, `gain_high_noise_bound` gives the dimension-free
   high-noise bound `g_r(f) ≤ (W + r² D)/(v - 2t) + 2 r² v / t²`.
6. `dictator_disagreement_bound`: quantitative high-noise stability
   `ε ≤ (D + 51 √D / (2W)) / 2` for a signed dictator when `W > 0`;
7. `near_dictator_gain_bound`: near-dictator cap `g_s(f) ≤ 1 + 4 √ε` for all `0 < s ≤ 1`;
8. `high_noise_stability`: dimension-uniform high-noise stability near signed dictators
   for arbitrary (including unbalanced) Boolean functions;
9. `two_noise_regret_lower_bound`: explicit quantitative two-noise separation across all
   `n ≥ 3`, all Boolean `f`, all `0 < r ≤ 10⁻⁴⁰`, and all `s ∈ (0, 1]` with `s² ≥ 9/10`;
10. `no_simultaneous_asymptotic_optimum`: resolution of Weinberger and Shayevitz's
    no-simultaneous-asymptotic-optimum conjecture (`arXiv:1607.02381v1` §V p. 16) on
    the additive total SMSE regret scale across interior noise levels `α ∈ (0, 1/2)`.
-/

@[expose] public section

namespace WeinbergerShayevitzQuadraticLoss

open scoped BigOperators

/-- Zero-one real encoding of a Boolean bit: `true ↦ 1`, `false ↦ 0`. -/
def bitVal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Signed encoding of a Boolean bit: `true ↦ 1`, `false ↦ -1`. -/
def bitSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Channel transition weight `P(Y = y | X = x)` for `n` independent memoryless
binary symmetric channels `BSC(α)` with crossover probability `α`. -/
def bscWeight (α : ℝ) {n : ℕ} (x y : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if x i = y i then 1 - α else α

/-- Joint probability `P(X = x, Y = y)` for uniform `X ∈ {0, 1}^n` and
independent `BSC(α)` output `Y`. -/
noncomputable def jointProb (α : ℝ) {n : ℕ} (x y : Fin n → Bool) : ℝ :=
  (1 / (2 : ℝ) ^ n) * bscWeight α x y

/-- Joint probability `P(Y_{<i} = pre, f(X) = b)` of observing prefix `pre`
and revealed advice bit `b = f(X)`. -/
noncomputable def prefixAdviceProb (α : ℝ) {n : ℕ} (f : (Fin n → Bool) → Bool)
    (i : Fin n) (pre : Fin i.val → Bool) (b : Bool) : ℝ :=
  ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
    if f x = b ∧ ∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j
    then jointProb α x y
    else 0

/-- Joint probability `P(Y_{<i} = pre, Y_i = 1, f(X) = b)`. -/
noncomputable def prefixAdviceNextOneProb (α : ℝ) {n : ℕ} (f : (Fin n → Bool) → Bool)
    (i : Fin n) (pre : Fin i.val → Bool) (b : Bool) : ℝ :=
  ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
    if f x = b ∧ (∀ j : Fin i.val, y ⟨j.val, lt_trans j.isLt i.isLt⟩ = pre j) ∧ y i = true
    then jointProb α x y
    else 0

/-- Bayes-optimal sequential predictor `Q_i(pre, b) = P(Y_i = 1 | Y_{<i} = pre, f(X) = b)`
(taking value `0` on zero-probability conditioning events via real division `0 / 0 = 0`). -/
noncomputable def bayesPredictor (α : ℝ) {n : ℕ} (f : (Fin n → Bool) → Bool)
    (i : Fin n) (pre : Fin i.val → Bool) (b : Bool) : ℝ :=
  prefixAdviceNextOneProb α f i pre b / prefixAdviceProb α f i pre b

/-- Total expected squared sequential prediction error of an arbitrary sequential
predictor `q` predicting `Y_i` from `(Y_{<i}, f(X))`. -/
noncomputable def seqPredError (α : ℝ) {n : ℕ} (f : (Fin n → Bool) → Bool)
    (q : (i : Fin n) → (Fin i.val → Bool) → Bool → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
    jointProb α x y *
      (bitVal (y i) - q i (fun j => y ⟨j.val, lt_trans j.isLt i.isLt⟩) (f x)) ^ 2

/-- Sequential mean-squared prediction error `M_α(f) = ∑_{i=0}^{n-1} E[(Y_i - Q_i)²]`
(Weinberger–Shayevitz, arXiv:1607.02381v1 eq. (4)). -/
noncomputable def smse (α : ℝ) {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  seqPredError α f (bayesPredictor α f)

/-- Minimum sequential mean-squared error `min_g M_α(g)` over all Boolean functions
`g : (Fin n → Bool) → Bool` (with no balance restriction). -/
noncomputable def minSmse (α : ℝ) (n : ℕ) : ℝ :=
  (Finset.univ.image (fun g : (Fin n → Bool) → Bool => smse α g)).min'
    (Finset.image_nonempty.mpr ⟨fun _ => false, Finset.mem_univ _⟩)

/-- Additive total-cost SMSE regret `M_α(f) - min_g M_α(g)`. -/
noncomputable def smseRegret (α : ℝ) {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  smse α f - minSmse α n

/-- Signed Boolean function `F(x) = 2 f(x) - 1 ∈ {-1, 1}`. -/
def boolToSign {n : ℕ} (f : (Fin n → Bool) → Bool) : (Fin n → Bool) → ℝ :=
  fun x => bitSign (f x)

/-- Signed dictator Boolean function: `x ↦ x_j` if `σ = true`, or `x ↦ ¬x_j` if `σ = false`. -/
def signedDictator {n : ℕ} (σ : Bool) (j : Fin n) : (Fin n → Bool) → Bool :=
  fun x => if σ then x j else !(x j)

/-- Three-bit majority on the first three coordinates of `x : Fin n → Bool` (for `3 ≤ n`). -/
def maj3 {n : ℕ} (hn : 3 ≤ n) : (Fin n → Bool) → Bool :=
  fun x =>
    (x ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩ &&
      x ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) hn⟩) ||
    (x ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩ &&
      x ⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hn⟩) ||
    (x ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) hn⟩ &&
      x ⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hn⟩)

/-- Uniform average `E[φ(X)] = 2⁻ⁿ ∑_{x ∈ {0,1}^n} φ(x)` over the Boolean cube. -/
noncomputable def cubeAvg {n : ℕ} (φ : (Fin n → Bool) → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, φ x

/-- Degree-1 Walsh–Fourier coefficient `a_i = E[φ(X) Z_i]` with signed coordinate `Z_i = 2 X_i - 1 = bitSign (x i)`. -/
noncomputable def deg1Coeff {n : ℕ} (φ : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ :=
  cubeAvg (fun x => φ x * bitSign (x i))

/-- Total degree-1 Fourier weight `W = ∑_i a_i²`. -/
noncomputable def deg1Weight {n : ℕ} (φ : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ i : Fin n, (deg1Coeff φ i) ^ 2

/-- Variance `v = 1 - (E[F])²` of the signed Boolean function `F = boolToSign f`. -/
noncomputable def boolVar {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  1 - (cubeAvg (boolToSign f)) ^ 2

/-- Higher-degree Fourier weight `D = v - W = 1 - μ² - ∑_i a_i²`. -/
noncomputable def highDegWeight {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  boolVar f - deg1Weight (boolToSign f)

/-- Uniform disagreement probability `P(f(X) ≠ g(X))` between two Boolean functions. -/
noncomputable def disagreementProb {n : ℕ} (f g : (Fin n → Bool) → Bool) : ℝ :=
  cubeAvg (fun x => if f x ≠ g x then 1 else 0)

/-- Normalized sequential prediction gain `g_r(f) = (n - 4 M_{(1 - r)/2}(f)) / r²`
at channel correlation `r = 1 - 2α`. -/
noncomputable def normGain (r : ℝ) {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ((n : ℝ) - 4 * smse ((1 - r) / 2) f) / r ^ 2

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
  sorry

/-- C02: Exact sequential mean-squared error of any signed dictator `±X_j`. -/
theorem smse_dictator
    {n : ℕ} (j : Fin n) (σ : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    smse α (signedDictator σ j) = ((n : ℝ) - (1 - 2 * α) ^ 2) / 4 := by
  sorry

/-- C03: Exact sequential mean-squared error of three-bit majority `Maj_3` for `n ≥ 3`. -/
theorem smse_maj3
    {n : ℕ} (hn : 3 ≤ n) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let u : ℝ := (1 - 2 * α) ^ 2
    smse α (maj3 hn) =
      ((n : ℝ) - u * (1 / 4 + 1 / (4 - u) + (2 + u + u ^ 2) / 8)) / 4 := by
  sorry

/-- C04: Dimension-free variance bound `g_r(f) ≤ 2 √v` for every Boolean function `f`
and correlation `r ∈ (0, 1]`. -/
theorem gain_le_two_sqrt_var
    {n : ℕ} (f : (Fin n → Bool) → Bool) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    normGain r f ≤ 2 * Real.sqrt (boolVar f) := by
  sorry

/-- C05: Dimension-free high-noise denominator-control bound on normalized prediction gain. -/
theorem gain_high_noise_bound
    {n : ℕ} (f : (Fin n → Bool) → Bool) (r t : ℝ)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (ht0 : 0 < t) (htv : 2 * t < boolVar f) :
    normGain r f ≤
      (deg1Weight (boolToSign f) + r ^ 2 * highDegWeight f) / (boolVar f - 2 * t) +
      2 * r ^ 2 * boolVar f / t ^ 2 := by
  sorry

/-- C06: Quantitative high-noise concentration onto a signed dictator whenever `W > 0`. -/
theorem dictator_disagreement_bound
    {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hW : 0 < deg1Weight (boolToSign f)) :
    ∃ (σ : Bool) (j : Fin n),
      disagreementProb f (signedDictator σ j) ≤
        (highDegWeight f +
          51 * Real.sqrt (highDegWeight f) / (2 * deg1Weight (boolToSign f))) / 2 := by
  sorry

/-- C07: Near-dictator upper bound `g_s(f) ≤ 1 + 4 √ε` at every correlation `s ∈ (0, 1]`. -/
theorem near_dictator_gain_bound
    {n : ℕ} (f : (Fin n → Bool) → Bool) (σ : Bool) (j : Fin n)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    normGain s f ≤ 1 + 4 * Real.sqrt (disagreementProb f (signedDictator σ j)) := by
  sorry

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
  sorry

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
  sorry

/-- C10: Headline resolution of Weinberger and Shayevitz's conjecture (`arXiv:1607.02381v1`
§V p. 16): no sequence of Boolean functions `f_n` simultaneously asymptotically minimizes
total sequential mean-squared error across all interior noise levels `α ∈ (0, 1/2)`. -/
theorem no_simultaneous_asymptotic_optimum
    (f : (n : ℕ) → (Fin n → Bool) → Bool) :
    ¬ (∀ α : ℝ, 0 < α → α < 1 / 2 →
      Filter.Tendsto (fun n => smseRegret α (f n)) Filter.atTop (nhds 0)) := by
  sorry

end WeinbergerShayevitzQuadraticLoss
