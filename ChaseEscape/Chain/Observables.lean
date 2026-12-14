module

public import ChaseEscape.Chain.Support
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Observable bookkeeping for the terminal jump-chain state

This file collects cast-safe coordinate identities and the elementary linearity and indicator
formulas for `expect` and `prob`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ChaseEscape.Chain

/-- The real-cast total-population identity on every state reached by the chain. -/
theorem stepIter_total_cast {lam : ℝ} {N n : ℕ} {y : State}
    (hy : y ∈ (stepIter lam n (N, 1, 1)).support) :
    (N : ℝ) + 2 = (S y : ℝ) + (I y : ℝ) + (R y : ℝ) := by
  have h := (invariant_of_mem_support_stepIter hy).1
  exact_mod_cast h.symm

/-- The real-cast total-population identity on the support of `final`. -/
theorem final_total_cast {lam : ℝ} {N : ℕ} {y : State}
    (hy : y ∈ (final lam N).support) :
    (N : ℝ) + 2 = (S y : ℝ) + (I y : ℝ) + (R y : ℝ) :=
  stepIter_total_cast hy

/-- With `N - S` infections and `R - 1` recoveries, `I = 1 + (N - S) - (R - 1)` after real
casts; all subtractions on the right are ordinary real subtractions. -/
theorem final_I_cast {lam : ℝ} {N : ℕ} {y : State} (hy : y ∈ (final lam N).support) :
    (I y : ℝ) = 1 + ((N : ℝ) - (S y : ℝ)) - ((R y : ℝ) - 1) := by
  have h := final_total_cast hy
  linarith

/-- On extinction, `I = N + 2 - R` with real casts. -/
theorem final_I_cast_of_S_eq_zero {lam : ℝ} {N : ℕ} {y : State}
    (hy : y ∈ (final lam N).support) (hS : S y = 0) :
    (I y : ℝ) = (N : ℝ) + 2 - (R y : ℝ) := by
  have h := final_total_cast hy
  simp [hS] at h
  linarith

/-- Off extinction, `N - R = S - 2` with real casts. -/
theorem final_N_sub_R_of_S_ne_zero {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N)
    {y : State} (hy : y ∈ (final lam N).support) (hS : S y ≠ 0) :
    (N : ℝ) - (R y : ℝ) = (S y : ℝ) - 2 := by
  have hI := (final_bounds_of_S_ne_zero hlam hN hy hS).1
  have h := final_total_cast hy
  rw [hI] at h
  norm_num at h
  linarith

/-- On the complement of `Eext`, `N - R = S - 2` with real casts. -/
theorem final_N_sub_R_of_not_mem_Eext {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N)
    {y : State} (hy : y ∈ (final lam N).support) (hyE : y ∉ Eext) :
    (N : ℝ) - (R y : ℝ) = (S y : ℝ) - 2 :=
  final_N_sub_R_of_S_ne_zero hlam hN hy hyE

/-- Expectations depend only on values on the support of `final`. -/
theorem expect_congr_support {lam : ℝ} {N : ℕ} {f g : State → ℝ}
    (h : ∀ x ∈ (final lam N).support, f x = g x) : expect lam N f = expect lam N g := by
  rw [expect_eq_sum, expect_eq_sum]
  apply Finset.sum_congr rfl
  intro x _hx
  by_cases hx : x ∈ (final lam N).support
  · rw [h x hx]
  · have hx0 : (final lam N) x = 0 := by simpa [PMF.mem_support_iff] using hx
    simp [hx0]

/-- Expectation is additive; no extra integrability hypotheses are needed. -/
theorem expect_add {lam : ℝ} {N : ℕ} (f g : State → ℝ) :
    expect lam N (fun x => f x + g x) = expect lam N f + expect lam N g := by
  unfold expect
  exact integral_add (final_integrable f) (final_integrable g)

/-- Expectation is subtractive; no extra integrability hypotheses are needed. -/
theorem expect_sub {lam : ℝ} {N : ℕ} (f g : State → ℝ) :
    expect lam N (fun x => f x - g x) = expect lam N f - expect lam N g := by
  unfold expect
  exact integral_sub (final_integrable f) (final_integrable g)

/-- The expectation of a constant is that constant. -/
theorem expect_const {lam : ℝ} {N : ℕ} (c : ℝ) :
    expect lam N (fun _ => c) = c := by
  unfold expect
  simp

/-- Expectation of `c - f` is `c` minus the expectation of `f`. -/
theorem expect_const_sub {lam : ℝ} {N : ℕ} (c : ℝ) (f : State → ℝ) :
    expect lam N (fun x => c - f x) = c - expect lam N f := by
  unfold expect
  rw [integral_sub (integrable_const c) (final_integrable f), integral_const]
  simp

/-- The expected real-cast total population is `N + 2`. -/
theorem expect_total {lam : ℝ} {N : ℕ} :
    expect lam N (fun x => (S x : ℝ) + (I x : ℝ) + (R x : ℝ)) = (N : ℝ) + 2 := by
  calc
    expect lam N (fun x => (S x : ℝ) + (I x : ℝ) + (R x : ℝ)) =
        expect lam N (fun _ => (N : ℝ) + 2) :=
      expect_congr_support fun _x hx => (final_total_cast hx).symm
    _ = (N : ℝ) + 2 := expect_const _

/-- The expectation of `N - R` is `N` minus the expectation of `R`. -/
theorem expect_N_sub_R {lam : ℝ} {N : ℕ} :
    expect lam N (fun x => (N : ℝ) - (R x : ℝ)) =
      (N : ℝ) - expect lam N (fun x => (R x : ℝ)) :=
  expect_const_sub _ _

/-- The expectation of an indicator is the corresponding probability. -/
theorem expect_indicator_one {lam : ℝ} {N : ℕ} (A : Set State) :
    expect lam N (A.indicator fun _ => (1 : ℝ)) = prob lam N A := by
  unfold expect prob
  exact integral_indicator_one MeasurableSet.of_discrete

/-- The expectation of the `Eext` indicator is the extinction probability. -/
theorem expect_Eext_indicator {lam : ℝ} {N : ℕ} :
    expect lam N (Eext.indicator fun _ => (1 : ℝ)) = prob lam N Eext :=
  expect_indicator_one Eext

/-- The probability of a complementary final-state event is one minus the original mass. -/
theorem prob_compl {lam : ℝ} {N : ℕ} (A : Set State) :
    prob lam N Aᶜ = 1 - prob lam N A := by
  unfold prob finalLaw
  change (final lam N).toMeasure.real Aᶜ = 1 - (final lam N).toMeasure.real A
  exact probReal_compl_eq_one_sub MeasurableSet.of_discrete

/-- The extinction and non-extinction probabilities add to one. -/
theorem prob_Eext_add_compl {lam : ℝ} {N : ℕ} :
    prob lam N Eext + prob lam N Eextᶜ = 1 := by
  rw [prob_compl]
  ring

/-- As a finite sum, a probability is the sum of the terminal masses weighted by the event
indicator. -/
theorem prob_eq_sum {lam : ℝ} {N : ℕ} (A : Set State) :
    prob lam N A = ∑ x ∈ finalSupport N,
      ((final lam N) x).toReal * A.indicator (fun _ => (1 : ℝ)) x := by
  rw [← expect_indicator_one, expect_eq_sum]

/-- An observable splits into its restrictions to any event and its complement. -/
theorem expect_indicator_add_compl {lam : ℝ} {N : ℕ} (f : State → ℝ) (A : Set State) :
    expect lam N f = expect lam N (A.indicator f) + expect lam N (Aᶜ.indicator f) := by
  calc
    expect lam N f = expect lam N (fun x => A.indicator f x + Aᶜ.indicator f x) := by
      apply expect_congr_support
      intro x _hx
      by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
    _ = expect lam N (A.indicator f) + expect lam N (Aᶜ.indicator f) :=
      expect_add _ _

/-- An observable splits into its restrictions to `Eext` and its complement. -/
theorem expect_Eext_add_compl {lam : ℝ} {N : ℕ} (f : State → ℝ) :
    expect lam N f = expect lam N (Eext.indicator f) + expect lam N (Eextᶜ.indicator f) :=
  expect_indicator_add_compl f Eext

end ChaseEscape.Chain
