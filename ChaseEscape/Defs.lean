module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The chase-escape process on the complete graph: definitions

The chase-escape process on the complete graph `K_{N+2}` with infection rate `λ > 0` starts with
`N` susceptible, one infected and one recovered individual. Each infected individual infects each
susceptible individual at rate `λ`, and each recovered individual turns each infected individual
into a recovered one at rate `1`; the process is stopped once no susceptible or no infected
individual remains.

On the complete graph the counts `(S, I, R)` form a Markov chain: from a state with `s > 0`
susceptible and `i > 0` infected individuals, an infection happens at total rate `λ s i` and a
recovery at total rate `r i`. Theorems 1–7 are about the state at absorption,
whose law is that of the embedded jump chain at its absorption: this file defines the process
through that jump chain. From `(s, i, r)` with `s > 0` and `i > 0`, the chain moves to
`(s - 1, i + 1, r)` with probability `λ s / (λ s + r)` and to `(s, i - 1, r + 1)` with probability
`r / (λ s + r)`; the states with `s = 0` or `i = 0` are absorbing.

Starting from `(N, 1, 1)`, the chain is absorbed after at most `2 N - 1` steps, so its state
after `2 N` steps is its absorbing state. For `N = 0` the start is absorbing. For `N ≥ 1`, each
step is an infection (at most `N` of them) or a recovery. If the last step is a recovery, it
makes `I = 0`, so there were at most `N - 1` infections and at most `N` recoveries. If it is an
infection, it is the `N`-th one, and just before it there had been `N - 1` infections and, since
`I > 0`, at most `N - 1` recoveries. Both cases give at most `2 N - 1` steps.

The real parameter `λ` is written `lam`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ChaseEscape

/-- A state `(s, i, r)`: the numbers of susceptible, infected and recovered individuals. -/
abbrev State := ℕ × ℕ × ℕ

/-- The number of susceptible individuals of a state. -/
def S (x : State) : ℕ := x.1

/-- The number of infected individuals of a state. -/
def I (x : State) : ℕ := x.2.1

/-- The number of recovered individuals of a state. -/
def R (x : State) : ℕ := x.2.2

/-- The probability that the next event is an infection, from an active state (`s > 0`,
`i > 0`) with `s` susceptible and `r` recovered individuals: `λ s / (λ s + r)`. -/
noncomputable def pInf (lam : ℝ) (x : State) : ℝ := lam * S x / (lam * S x + R x)

lemma pInf_nonneg {lam : ℝ} (hlam : 0 < lam) (x : State) : 0 ≤ pInf lam x := by
  unfold pInf; positivity

lemma pInf_le_one {lam : ℝ} (hlam : 0 < lam) (x : State) : pInf lam x ≤ 1 := by
  unfold pInf
  rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ lam * S x + R x) with h | h
  · rw [← h, div_zero]; exact zero_le_one
  · rw [div_le_one h]; linarith [(Nat.cast_nonneg (R x) : (0 : ℝ) ≤ R x)]

/-- The law on `Bool` giving `true` probability `p` and `false` probability `1 - p`. -/
noncomputable def coin (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
      ← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1), add_sub_cancel, ENNReal.ofReal_one])

/-- One step of the embedded jump chain of the chase-escape process with infection rate `λ`.
From `(s, i, r)` with `s > 0` and `i > 0`, it moves to `(s - 1, i + 1, r)` with probability
`λ s / (λ s + r)` and to `(s, i - 1, r + 1)` otherwise; every other state is absorbing. For
`λ ≤ 0`, which the results exclude, every state is declared absorbing. -/
noncomputable def step (lam : ℝ) (x : State) : PMF State :=
  if h : 0 < lam ∧ 0 < S x ∧ 0 < I x then
    (coin (pInf lam x) (pInf_nonneg h.1 x) (pInf_le_one h.1 x)).map
      (fun b => if b then (S x - 1, I x + 1, R x) else (S x, I x - 1, R x + 1))
  else PMF.pure x

/-- The law of the state of the jump chain after `n` steps, started from `x`. -/
noncomputable def stepIter (lam : ℝ) : ℕ → State → PMF State
  | 0, x => PMF.pure x
  | n + 1, x => (stepIter lam n x).bind (step lam)

/-- The law of the final (absorbing) state `(S^(N), I^(N), R^(N))` of the chase-escape process
on `K_{N+2}` with infection rate `λ`, started with `N` susceptible, one infected and one
recovered individual: the state of the jump chain after `2 N` steps, by which time it is
absorbed. -/
noncomputable def final (lam : ℝ) (N : ℕ) : PMF State := stepIter lam (2 * N) (N, 1, 1)

/-- The final state as a probability measure on `ℕ × ℕ × ℕ`. -/
noncomputable def finalLaw (lam : ℝ) (N : ℕ) : ProbabilityMeasure State :=
  ⟨(final lam N).toMeasure, inferInstance⟩

/-- The law of a real observable `f` of the final state. -/
noncomputable def lawOf (lam : ℝ) (N : ℕ) (f : State → ℝ) : ProbabilityMeasure ℝ :=
  (finalLaw lam N).map f

/-- The probability of a set of final states. -/
noncomputable def prob (lam : ℝ) (N : ℕ) (A : Set State) : ℝ :=
  ((finalLaw lam N : Measure State)).real A

/-- The expectation of a real observable of the final state. -/
noncomputable def expect (lam : ℝ) (N : ℕ) (f : State → ℝ) : ℝ :=
  ∫ x, f x ∂(finalLaw lam N : Measure State)

/-- The event `E_ext^N` that at some time no susceptible individual remains: for the stopped
process, the final state has no susceptible individual. -/
def Eext : Set State := {x | S x = 0}

/-- Convergence in distribution of real random variables, given by their laws: weak
convergence of the laws. -/
def ConvInDist (μs : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ) : Prop :=
  Tendsto μs atTop (𝓝 μ)

/-- "The convergence in distribution `μ_N ⇒ μ` holds in `L^p`", read on the laws: convergence in distribution, finite `p`-th absolute moments of every `μ_N` and
of `μ`, and convergence of the `p`-th absolute moments. For `p ≥ 1` this is equivalent to the
existence of random variables on one probability space, with laws `μ_N` and `μ`, that converge
in `L^p` (Skorokhod's representation and Vitali's theorem); that equivalence is not proved
here. -/
def ConvInLp (p : ℝ) (μs : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ) : Prop :=
  ConvInDist μs μ ∧ (∀ N, Integrable (fun x : ℝ => |x| ^ p) (μs N : Measure ℝ)) ∧
    Integrable (fun x : ℝ => |x| ^ p) (μ : Measure ℝ) ∧
    Tendsto (fun N => ∫ x, |x| ^ p ∂(μs N : Measure ℝ)) atTop
      (𝓝 (∫ x, |x| ^ p ∂(μ : Measure ℝ)))

/-- The exponential law of parameter `1`, as a probability measure. -/
noncomputable def expOne : ProbabilityMeasure ℝ :=
  ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩

/-- The law of `Exp(1)^λ`. -/
noncomputable def powExpLaw (lam : ℝ) : ProbabilityMeasure ℝ :=
  expOne.map fun x => x ^ lam

/-- The law `Exp(Exp(1)^{1/λ})` of an exponential random variable with independent random
parameter `Exp(1)^{1/λ}`, realized as the law of `X / E^{1/λ}` for independent `X` and `E` with
law `Exp(1)` (given `E = e > 0`, `X / e^{1/λ}` has law `Exp(e^{1/λ})`). -/
noncomputable def expOfPowExpLaw (lam : ℝ) : ProbabilityMeasure ℝ :=
  (expOne.prod expOne).map fun z => z.1 / z.2 ^ (1 / lam)

/-- The law `½ δ₁ + (1 + x)⁻² 𝟙_{[0,1]}(x) dx` of Theorem 3 (ii). -/
noncomputable def recoveredCriticalMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 +
    volume.withDensity (Set.indicator (Set.Icc 0 1) fun x => ENNReal.ofReal ((1 + x) ^ (-2 : ℤ)))

/-- The law `½ δ₀ + (2 - x)⁻² 𝟙_{[0,1]}(x) dx`, the corrected limit of Theorem 4 (ii) (the
paper prints the density part only, whose mass is `1/2`). -/
noncomputable def infectedCriticalMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
    volume.withDensity (Set.indicator (Set.Icc 0 1) fun x => ENNReal.ofReal ((2 - x) ^ (-2 : ℤ)))

/-- The golden threshold `(√5 - 1)/2` of Theorem 6 (i). -/
noncomputable def goldenThreshold : ℝ := (Real.sqrt 5 - 1) / 2

end ChaseEscape
