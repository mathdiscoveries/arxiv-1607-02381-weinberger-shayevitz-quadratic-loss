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
# Core Definitions for Sequential Quadratic Prediction

Verbatim copies of the specification definitions in `Challenge.lean`.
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

end WeinbergerShayevitzQuadraticLoss
