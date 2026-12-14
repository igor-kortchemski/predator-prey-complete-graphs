module

public import ChaseEscape.Defs
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Data.Set.Card

/-!
# The decoupled clock model, Yule processes and Poisson processes

Section 1 of the paper replaces the chase-escape process by two independent processes: a pure
death chain `𝒮_N` started from `N`, in which each individual dies at rate `λ`, and a pure birth
chain `ℛ` started from `1`, in which each individual gives birth at rate `1`. The `i`-th jump
time `σ_N(i)` of `𝒮_N` and the `i`-th jump time `ρ(i)` of `ℛ` have independent exponential gaps:
`σ_N(i+1) - σ_N(i)` has law `Exp(λ(N - i))` and `ρ(i) - ρ(i-1)` has law `Exp(i)`. This file
realizes them on one probability space, from two independent sequences of independent `Exp(1)`
variables (an `Exp(1)` variable divided by `c > 0` has law `Exp(c)`).

It also defines a Yule process from the lifetimes of its individuals, as in the paper
(Section 1.2), and the Poisson process of intensity `1` from its exponential gaps.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ChaseEscape

/-! ## The clock model -/

/-- The sample space of the clock model: two sequences of reals. -/
abbrev ClockSpace := (ℕ → ℝ) × (ℕ → ℝ)

/-- The law of the clock model: the two sequences are independent, made of independent
`Exp(1)` variables. -/
noncomputable def clockMeasure : Measure ClockSpace :=
  (Measure.infinitePi fun _ : ℕ => expMeasure 1).prod
    (Measure.infinitePi fun _ : ℕ => expMeasure 1)

/-- `σ_N(i)`, the `i`-th jump time of the death chain `𝒮_N` (for `0 ≤ i ≤ N`): the sum of the
independent gaps `ω.1 m / (λ (m + 1))`, of law `Exp(λ (m + 1))`, for `N - i ≤ m < N`. The
coordinate `ω.1 m / (λ (m + 1))` is the gap between the `m`-th and `(m+1)`-th births of one Yule
process of parameter `λ`, so `σ_N(i)` is that process's time from its `(N - i)`-th to its `N`-th
birth, as in the paper's coupling (Section 1.2), where the same Yule process serves for every `N`.
For `i > N` the sum stops changing: `σ_N(i) = σ_N(N)`; only `i ≤ N` is used. -/
noncomputable def sigma (lam : ℝ) (N i : ℕ) (ω : ClockSpace) : ℝ :=
  ∑ m ∈ Finset.Ico (N - i) N, ω.1 m / (lam * ((m : ℝ) + 1))

/-- `ρ(i)`, the `i`-th jump time of the birth chain `ℛ`: the sum of the independent gaps
`ω.2 k / (k + 1)`, of law `Exp(k + 1)`, for `k < i`. -/
noncomputable def rho (i : ℕ) (ω : ClockSpace) : ℝ :=
  ∑ k ∈ Finset.range i, ω.2 k / ((k : ℝ) + 1)

/-- `𝒮̄_N(t)`, the number of jumps of `𝒮_N` on `[0, t]`: the number of `1 ≤ i ≤ N` with
`σ_N(i) ≤ t`. -/
noncomputable def sbar (lam : ℝ) (N : ℕ) (t : ℝ) (ω : ClockSpace) : ℕ :=
  ((Finset.Icc 1 N).filter fun i => sigma lam N i ω ≤ t).card

/-- `𝒮_N(t) = N - 𝒮̄_N(t)`, the number of susceptible individuals of the death chain at time
`t`. -/
noncomputable def sN (lam : ℝ) (N : ℕ) (t : ℝ) (ω : ClockSpace) : ℕ := N - sbar lam N t ω

/-- `ℛ(t)`, the number of recovered individuals of the birth chain at time `t`: `1` plus the
number of `i ≥ 1` with `ρ(i) ≤ t` (`Set.ncard` counts `0` for an infinite set, which happens
only on a null set). -/
noncomputable def rProc (t : ℝ) (ω : ClockSpace) : ℕ :=
  1 + {i : ℕ | 1 ≤ i ∧ rho i ω ≤ t}.ncard

/-- One step of the merged process: from the state `x` reached after `j` jumps of `𝒮_N` and `k`
jumps of `ℛ`, the next jump is that of `𝒮_N` if `σ_N(j + 1) < ρ(k + 1)` and that of `ℛ`
otherwise; nothing happens once no susceptible or no infected individual remains. The state
carries `(s, i, r, j, k)`. -/
noncomputable def mergeStep (lam : ℝ) (N : ℕ) (ω : ClockSpace) :
    State × ℕ × ℕ → State × ℕ × ℕ
  | ((s, i, r), j, k) =>
    if s = 0 ∨ i = 0 then ((s, i, r), j, k)
    else if sigma lam N (j + 1) ω < rho (k + 1) ω then ((s - 1, i + 1, r), j + 1, k)
    else ((s, i - 1, r + 1), j, k + 1)

/-- The state `(𝒮_N(T_n), N + 2 - 𝒮_N(T_n) - ℛ(T_n), ℛ(T_n))` of the merged process after its
`n`-th jump (stopped at time `T`), with `T_0 = 0` and `(𝒮_N, ℛ)(0) = (N, 1)`. -/
noncomputable def mergePath (lam : ℝ) (N n : ℕ) (ω : ClockSpace) : State :=
  ((mergeStep lam N ω)^[n] ((N, 1, 1), 0, 0)).1

/-- The final state of the merged process: its state after `2 N` jumps. -/
noncomputable def mergeFinal (lam : ℝ) (N : ℕ) (ω : ClockSpace) : State := mergePath lam N (2 * N) ω

open Classical in
/-- The time `T = σ_N(N) ∧ ρ(min {1 ≤ i ≤ N : ρ(i) < σ_N(i)})` at which the merged process stops
(with `min ∅ = ∞`, the second term is then absent). -/
noncomputable def stopTime (lam : ℝ) (N : ℕ) (ω : ClockSpace) : ℝ :=
  if h : ∃ i, 1 ≤ i ∧ i ≤ N ∧ rho i ω < sigma lam N i ω then
    min (sigma lam N N ω) (rho (Nat.find h) ω)
  else sigma lam N N ω

/-! ## Yule processes -/

/-- The death times of the individuals alive after the `k`-th split in a Yule process of
parameter `λ` built from the lifetimes `ω 0, ω 1, …`: the first individual lives `ω 0`; at the
`k`-th split (`k ≥ 1`) the individual with the smallest death time `J_k` dies and two
individuals with lifetimes `ω (2k - 1)` and `ω (2k)` are born. -/
noncomputable def yuleAlive (ω : ℕ → ℝ) : ℕ → List ℝ
  | 0 => [ω 0]
  | k + 1 =>
    let J := ((yuleAlive ω k).min?).getD 0
    ((yuleAlive ω k).erase J) ++ [J + ω (2 * k + 1), J + ω (2 * k + 2)]

/-- `J_k`, the `k`-th split time of the Yule process (`J_0 = 0`). -/
noncomputable def yuleJump (ω : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => ((yuleAlive ω k).min?).getD 0

/-- `Y_t`, the size at time `t` of the Yule process: `1` plus the number of splits in `[0, t]`
(`Set.ncard` counts `0` for an infinite set, which happens only on a null set). -/
noncomputable def yuleProc (ω : ℕ → ℝ) (t : ℝ) : ℕ :=
  1 + {k : ℕ | 1 ≤ k ∧ yuleJump ω k ≤ t}.ncard

/-- The law of the lifetimes of a Yule process of parameter `λ`: independent `Exp(λ)`
variables. -/
noncomputable def yuleMeasure (lam : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => expMeasure lam

/-- The terminal value `ℰ = lim_{t → ∞} e^{-λ t} Y_t` of a Yule process (a junk value where
the limit does not exist). -/
noncomputable def yuleTerminal (lam : ℝ) (ω : ℕ → ℝ) : ℝ :=
  limUnder atTop fun t : ℝ => Real.exp (-lam * t) * yuleProc ω t

/-! ## Poisson process -/

/-- The law of the gaps of a Poisson process of intensity `1`: independent `Exp(1)`
variables. -/
noncomputable def poissonGapMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => expMeasure 1

/-- `𝒫_t`, the Poisson process of intensity `1` started from `0`, built from its gaps
`ω 0, ω 1, …`: the number of `m ≥ 1` with `ω 0 + ⋯ + ω (m - 1) ≤ t`. -/
noncomputable def poissonProc (ω : ℕ → ℝ) (t : ℝ) : ℕ :=
  {m : ℕ | 1 ≤ m ∧ ∑ i ∈ Finset.range m, ω i ≤ t}.ncard

/-! ## Asymptotic vocabulary -/

/-- `x_n = oe(n)` (Definition 4.1, stated there for sequences of positive numbers):
there exist `ε, c, C > 0` with `x_n ≤ C e^{-c n^ε}` for every `n ≥ 1`. Here it is the bound
predicate on any real sequence. -/
def IsOe (x : ℕ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → x n ≤ C * Real.exp (-c * (n : ℝ) ^ ε)

end ChaseEscape
