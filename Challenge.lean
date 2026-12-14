/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib

/-!
# Chase-escape on complete graphs: statements of Theorems 1–7 and the other numbered results

Lean 4 formalization of arXiv:1312.5678 (version 3) by Igor Kortchemski, on the chase-escape (predator-prey)
process on large complete graphs. This file restates, with Mathlib imports only, every definition
reached by the 57 compared statements, under the names and with the bodies used in the full
formalization:

* the embedded jump chain of the chase-escape process on `K_{N+2}` and the law of its final state
  `(S^(N), I^(N), R^(N))` (`final`, `finalLaw`, `lawOf`, `prob`, `expect`), the limit laws and
  the modes of convergence (`ConvInDist`, `ConvInLp`) of Theorems 1–7;
* the decoupled clock model of Section 1 (`clockMeasure`, `sigma`, `rho`, `sbar`, `rProc`,
  `mergePath`, `stopTime`), a Yule process built from its individuals' lifetimes, the Poisson
  process of intensity `1`, and the laws `tauLaw`, `pairLaw` of Section 4. The paper takes the
  Yule process as given; here it is built recursively from its individuals' lifetimes
  (`yuleAlive`). The clock model uses the birth-time gaps of Proposition 1.3 (i) directly (in
  `sigma`); no declaration here links `sigma` to `yuleJump`.

Holes, supplied by the Solution. Each `sorry` below is a placeholder the Solution must fill with a
proof of exactly this statement; only the statement of a hole is compared, not its proof.

* the 57 statements (`-- statement`): Theorems 1–7 (36 statements) and Theorem 1.1,
  Propositions 1.2–1.4, Lemmas 2.1, 3.1, 4.2, 4.3, 4.5 and Corollary 4.4 (21 statements);
* four construction holes (`-- construction hole`), well-definedness facts used inside
  definitions, not part of the claims: `pInf_nonneg` and `pInf_le_one` (the infection
  probability lies in `[0, 1]`), and the two theorems `coin._proof_1` (the weights of a coin sum
  to `1`) and `expOne._proof_1` (`Exp(1)` is a probability measure), which carry the names of the
  auxiliary lemmas Lean extracts from the elaborated definitions `coin` and `expOne`.

The other auxiliary declarations Lean extracts from the definitions below are generated here under
the same names as in the full formalization and compared in full, proof included: `step._proof_1`
and `step._proof_2` (applications of `pInf_nonneg` and `pInf_le_one`), `finalLaw._proof_1`,
`ConvInDist._proof_1`, `recoveredCriticalMeasure._proof_1` and `_proof_2` (also used by
`infectedCriticalMeasure` and `goldenThreshold`), `goldenThreshold._proof_1` (instance arguments),
and the matchers `stepIter.match_1`, `mergeStep.match_1` and `yuleAlive.match_1` (also used by
`yuleJump`).
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

namespace ChaseEscape

/-! ## The chase-escape process

On the complete graph `K_{N+2}` with infection rate `λ > 0`, the process starts with `N`
susceptible, one infected and one recovered individual. Each infected individual infects each
susceptible one at rate `λ`; each recovered individual turns each infected one into a recovered
one at rate `1`; the process stops once no susceptible or no infected individual remains. The
counts `(S, I, R)` form a Markov chain, and the results are about its absorbing state, which is the
absorbing state of its embedded jump chain: from `(s, i, r)` with `s > 0` and `i > 0` the
chain moves to `(s - 1, i + 1, r)` with probability `λ s / (λ s + r)` and to `(s, i - 1, r + 1)`
otherwise. The paper defines the process as a continuous-time Markov chain on the colourings of the
vertices of `K_{N+2}`; here it is defined directly as this jump chain on the counts `(S, I, R)`,
whose transition probabilities are those used in the paper's proof of Theorem 1.1. The
identification of the two is not formalized. Started from `(N, 1, 1)`, it is absorbed after at most `2 N - 1` steps. The real
parameter `λ` is written `lam`. -/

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
  sorry -- construction hole

lemma pInf_le_one {lam : ℝ} (hlam : 0 < lam) (x : State) : pInf lam x ≤ 1 := by
  sorry -- construction hole

theorem coin._proof_1 : ∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
    ∑ a : Bool, (if a = true then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) = 1 := by
  sorry -- construction hole

/-- The law on `Bool` giving `true` probability `p` and `false` probability `1 - p`. -/
noncomputable def coin (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    (ChaseEscape.coin._proof_1 p hp0 hp1)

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

/-- "The convergence in distribution `μ_N ⇒ μ` holds in `L^p`", read on the laws: convergence in
distribution, finite `p`-th absolute moments of every `μ_N` and of `μ`, and convergence of the
`p`-th absolute moments. For `p ≥ 1` this is equivalent to the existence of random variables on
one probability space, with laws `μ_N` and `μ`, that converge in `L^p` (Skorokhod's
representation and Vitali's theorem); that equivalence is not proved here. -/
def ConvInLp (p : ℝ) (μs : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ) : Prop :=
  ConvInDist μs μ ∧ (∀ N, Integrable (fun x : ℝ => |x| ^ p) (μs N : Measure ℝ)) ∧
    Integrable (fun x : ℝ => |x| ^ p) (μ : Measure ℝ) ∧
    Tendsto (fun N => ∫ x, |x| ^ p ∂(μs N : Measure ℝ)) atTop
      (𝓝 (∫ x, |x| ^ p ∂(μ : Measure ℝ)))

theorem expOne._proof_1 : IsProbabilityMeasure (expMeasure 1) := by
  sorry -- construction hole

/-- The exponential law of parameter `1`, as a probability measure. -/
noncomputable def expOne : ProbabilityMeasure ℝ :=
  ⟨expMeasure 1, ChaseEscape.expOne._proof_1⟩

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

/-! ## The decoupled clock model, Yule and Poisson processes

Section 1 of the paper replaces the chase-escape process by two independent processes: a pure
death chain `𝒮_N` started from `N`, in which each individual dies at rate `λ`, and a pure birth
chain `ℛ` started from `1`, in which each individual gives birth at rate `1`. Their jump times
`σ_N(i)` and `ρ(i)` have independent exponential gaps, realized here from two independent
sequences of independent `Exp(1)` variables (an `Exp(1)` variable divided by `c > 0` has law
`Exp(c)`). -/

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

/-- The law of the gaps of a Poisson process of intensity `1`: independent `Exp(1)`
variables. -/
noncomputable def poissonGapMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => expMeasure 1

/-- `𝒫_t`, the Poisson process of intensity `1` started from `0`, built from its gaps
`ω 0, ω 1, …`: the number of `m ≥ 1` with `ω 0 + ⋯ + ω (m - 1) ≤ t`. -/
noncomputable def poissonProc (ω : ℕ → ℝ) (t : ℝ) : ℕ :=
  {m : ℕ | 1 ≤ m ∧ ∑ i ∈ Finset.range m, ω i ≤ t}.ncard

/-- `x_n = oe(n)` (Definition 4.1, stated there for sequences of positive numbers):
there exist `ε, c, C > 0` with `x_n ≤ C e^{-c n^ε}` for every `n ≥ 1`. Here it is the bound
predicate on any real sequence. -/
def IsOe (x : ℕ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → x n ≤ C * Real.exp (-c * (n : ℝ) ^ ε)

/-! ## Main results: Theorems 1 to 7

Convergences in distribution are weak convergences of laws (`ConvInDist`); "the convergence holds
in `L^p`" is `ConvInLp`. Theorems 4 (ii), 6 (iii) and 7 (iii) are stated in corrected form (see
their docstrings). -/

/-- Theorem 1, `λ ∈ (0, 1)`: `P(E_ext^N) → 0`. -/
theorem theorem1_subcritical (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    Tendsto (fun N => prob lam N Eext) atTop (𝓝 0) := by
  sorry -- statement

/-- Theorem 1, `λ = 1`: `P(E_ext^N) → 1/2`. -/
theorem theorem1_critical :
    Tendsto (fun N => prob 1 N Eext) atTop (𝓝 (1 / 2)) := by
  sorry -- statement

/-- Theorem 1, `λ > 1`: `P(E_ext^N) → 1`. -/
theorem theorem1_supercritical (lam : ℝ) (h1 : 1 < lam) :
    Tendsto (fun N => prob lam N Eext) atTop (𝓝 1) := by
  sorry -- statement

/-- Theorem 2 (i), `λ ∈ (0, 1)`: `S^(N) / N^{1-λ} → Exp(1)^λ` in distribution (display (1)). -/
theorem theorem2_i (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    ConvInDist (fun N => lawOf lam N fun x => (S x : ℝ) / (N : ℝ) ^ (1 - lam))
      (powExpLaw lam) := by
  sorry -- statement

/-- Theorem 2 (ii), `λ = 1`: for every `i ≥ 0`, `P(S^(N) = i) → 1/2^{i+1}`. -/
theorem theorem2_ii (i : ℕ) :
    Tendsto (fun N => prob 1 N {x | S x = i}) atTop (𝓝 (1 / 2 ^ (i + 1))) := by
  sorry -- statement

/-- Theorem 2 (iii), `λ > 1`: `S^(N) → 0` in probability. -/
theorem theorem2_iii (lam : ℝ) (h1 : 1 < lam) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => prob lam N {x | ε ≤ |(S x : ℝ)|}) atTop (𝓝 0) := by
  sorry -- statement

/-- Theorem 3 (i), `λ ∈ (0, 1)`: `(N - R^(N)) / N^{1-λ} → Exp(1)^λ` in distribution
(display (2)). -/
theorem theorem3_i (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    ConvInDist (fun N => lawOf lam N fun x => ((N : ℝ) - R x) / (N : ℝ) ^ (1 - lam))
      (powExpLaw lam) := by
  sorry -- statement

/-- Theorem 3 (ii), `λ = 1`: `R^(N) / N → ½ δ₁ + (1 + x)⁻² 𝟙_{[0,1]}(x) dx` in distribution
(display (3)); in particular that measure is a probability measure. -/
theorem theorem3_ii :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) = recoveredCriticalMeasure ∧
      ConvInDist (fun N => lawOf 1 N fun x => (R x : ℝ) / N) μ := by
  sorry -- statement

/-- Theorem 3 (iii), `λ > 1`: `R^(N) / N^{1/λ} → Exp(Exp(1)^{1/λ})` in distribution
(display (4)). -/
theorem theorem3_iii (lam : ℝ) (h1 : 1 < lam) :
    ConvInDist (fun N => lawOf lam N fun x => (R x : ℝ) / (N : ℝ) ^ (1 / lam))
      (expOfPowExpLaw lam) := by
  sorry -- statement

/-- Theorem 4 (i), `λ ∈ (0, 1)`: `I^(N) → 0` in probability. -/
theorem theorem4_i (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => prob lam N {x | ε ≤ |(I x : ℝ)|}) atTop (𝓝 0) := by
  sorry -- statement

/-- Theorem 4 (ii), `λ = 1`, corrected: `I^(N) / N → ½ δ₀ + (2 - x)⁻² 𝟙_{[0,1]}(x) dx` in
distribution. The paper's display (5) gives only the density part, whose total mass is `1/2`:
the atom at `0` carries the event that the infection dies out. -/
theorem theorem4_ii :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) = infectedCriticalMeasure ∧
      ConvInDist (fun N => lawOf 1 N fun x => (I x : ℝ) / N) μ := by
  sorry -- statement

/-- Theorem 4 (iii), `λ > 1`: `(N - I^(N)) / N^{1/λ} → Exp(Exp(1)^{1/λ})` in distribution
(display (6)). -/
theorem theorem4_iii (lam : ℝ) (h1 : 1 < lam) :
    ConvInDist (fun N => lawOf lam N fun x => ((N : ℝ) - I x) / (N : ℝ) ^ (1 / lam))
      (expOfPowExpLaw lam) := by
  sorry -- statement

/-- Theorem 5 (i), `λ ∈ (0, 1)`: the convergence (1) holds in `L^p` for `1 ≤ p < 1/λ`. -/
theorem theorem5_i_lp (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (p : ℝ) (hp1 : 1 ≤ p)
    (hp : p < 1 / lam) :
    ConvInLp p (fun N => lawOf lam N fun x => (S x : ℝ) / (N : ℝ) ^ (1 - lam))
      (powExpLaw lam) := by
  sorry -- statement

/-- Theorem 5 (i), `λ ∈ (0, 1)`: `E[S^(N)] ∼ N^{1-λ} Γ(λ + 1)`. -/
theorem theorem5_i_mean (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    (fun N => expect lam N fun x => (S x : ℝ)) ~[atTop]
      fun N => (N : ℝ) ^ (1 - lam) * Real.Gamma (lam + 1) := by
  sorry -- statement

/-- Theorem 5 (i), `λ ∈ (0, 1)`: the convergence (1) does not hold in `L^{1/λ}`. -/
theorem theorem5_i_not_lp (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    ¬ ConvInLp (1 / lam) (fun N => lawOf lam N fun x => (S x : ℝ) / (N : ℝ) ^ (1 - lam))
      (powExpLaw lam) := by
  sorry -- statement

/-- Theorem 5 (i), `λ ∈ (0, 1)`: `E[(S^(N) / N^{1-λ})^{1/λ}] → 1 + 1/λ`. -/
theorem theorem5_i_moment_crit (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    Tendsto (fun N => expect lam N fun x => ((S x : ℝ) / (N : ℝ) ^ (1 - lam)) ^ (1 / lam))
      atTop (𝓝 (1 + 1 / lam)) := by
  sorry -- statement

/-- Theorem 5 (i), `λ ∈ (0, 1)`: for `p > 1/λ`, `E[(S^(N) / N^{1-λ})^p] ∼ N^{pλ-1} / λ`. -/
theorem theorem5_i_moment_large (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (p : ℝ)
    (hp : 1 / lam < p) :
    (fun N => expect lam N fun x => ((S x : ℝ) / (N : ℝ) ^ (1 - lam)) ^ p) ~[atTop]
      fun N => (N : ℝ) ^ (p * lam - 1) / lam := by
  sorry -- statement

/-- Theorem 5 (ii), `λ = 1`: `E[S^(N)] → 2`. -/
theorem theorem5_ii_mean :
    Tendsto (fun N => expect 1 N fun x => (S x : ℝ)) atTop (𝓝 2) := by
  sorry -- statement

/-- Theorem 5 (ii), `λ = 1`: for `p > 1`, `E[(S^(N))^p] ∼ N^{p-1}`. -/
theorem theorem5_ii_moment (p : ℝ) (hp : 1 < p) :
    (fun N => expect 1 N fun x => (S x : ℝ) ^ p) ~[atTop] fun N => (N : ℝ) ^ (p - 1) := by
  sorry -- statement

/-- Theorem 5 (iii), `λ > 1`: for `p ≥ 1`, `E[(S^(N))^p] ∼ N^{p-1} / λ`. -/
theorem theorem5_iii_moment (lam : ℝ) (h1 : 1 < lam) (p : ℝ) (hp : 1 ≤ p) :
    (fun N => expect lam N fun x => (S x : ℝ) ^ p) ~[atTop]
      fun N => (N : ℝ) ^ (p - 1) / lam := by
  sorry -- statement

/-- Theorem 5 (iii), `λ > 1`: `E[S^(N)] → 1/λ`. -/
theorem theorem5_iii_mean (lam : ℝ) (h1 : 1 < lam) :
    Tendsto (fun N => expect lam N fun x => (S x : ℝ)) atTop (𝓝 (1 / lam)) := by
  sorry -- statement

/-- Theorem 6 (i), `0 < λ < (√5 - 1)/2`: `N - E[R^(N)] ∼ Γ(λ + 1) N^{1-λ}`. -/
theorem theorem6_i_below (lam : ℝ) (h0 : 0 < lam) (h1 : lam < goldenThreshold) :
    (fun N : ℕ => (N : ℝ) - expect lam N fun x => (R x : ℝ)) ~[atTop]
      fun N => Real.Gamma (lam + 1) * (N : ℝ) ^ (1 - lam) := by
  sorry -- statement

/-- Theorem 6 (i), `λ = (√5 - 1)/2`:
`N - E[R^(N)] ∼ (½ Γ(1 + 1/λ) + Γ(λ + 1)) N^{(3-√5)/2}`. -/
theorem theorem6_i_at :
    (fun N : ℕ => (N : ℝ) - expect goldenThreshold N fun x => (R x : ℝ)) ~[atTop]
      fun N => (1 / 2 * Real.Gamma (1 + 1 / goldenThreshold) +
        Real.Gamma (goldenThreshold + 1)) * (N : ℝ) ^ ((3 - Real.sqrt 5) / 2) := by
  sorry -- statement

/-- Theorem 6 (i), `(√5 - 1)/2 < λ < 1`: `N - E[R^(N)] ∼ ½ Γ(1 + 1/λ) N^{2-1/λ}`. -/
theorem theorem6_i_above (lam : ℝ) (h0 : goldenThreshold < lam) (h1 : lam < 1) :
    (fun N : ℕ => (N : ℝ) - expect lam N fun x => (R x : ℝ)) ~[atTop]
      fun N => 1 / 2 * Real.Gamma (1 + 1 / lam) * (N : ℝ) ^ (2 - 1 / lam) := by
  sorry -- statement

/-- Theorem 6 (i), `λ ∈ (0, 1)`: the convergence (2) holds in `L^1` if and only if
`λ < (√5 - 1)/2`. -/
theorem theorem6_i_lp (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    ConvInLp 1 (fun N => lawOf lam N fun x => ((N : ℝ) - R x) / (N : ℝ) ^ (1 - lam))
      (powExpLaw lam) ↔ lam < goldenThreshold := by
  sorry -- statement

/-- Theorem 6 (ii), `λ = 1`: the convergence (3) holds in `L^p` for every `p ≥ 1`. -/
theorem theorem6_ii_lp (p : ℝ) (hp : 1 ≤ p) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) = recoveredCriticalMeasure ∧
      ConvInLp p (fun N => lawOf 1 N fun x => (R x : ℝ) / N) μ := by
  sorry -- statement

/-- Theorem 6 (ii), `λ = 1`: `E[R^(N)] ∼ ln(2) N`. -/
theorem theorem6_ii_mean :
    (fun N => expect 1 N fun x => (R x : ℝ)) ~[atTop] fun N => Real.log 2 * N := by
  sorry -- statement

/-- Theorem 6 (iii), `λ > 1`: for `p ≥ 1`, the convergence (4) holds in `L^p` if and only if
`p < λ`. -/
theorem theorem6_iii_lp (lam : ℝ) (h1 : 1 < lam) (p : ℝ) (hp : 1 ≤ p) :
    ConvInLp p (fun N => lawOf lam N fun x => (R x : ℝ) / (N : ℝ) ^ (1 / lam))
      (expOfPowExpLaw lam) ↔ p < lam := by
  sorry -- statement

/-- Theorem 6 (iii), `λ > 1`, corrected: `E[R^(N)] ∼ Γ(1 - 1/λ) N^{1/λ}`. The paper prints the
constant `1/Γ(1 - 1/λ)`; the mean of the limit law `Exp(Exp(1)^{1/λ})` is `Γ(1 - 1/λ)`. -/
theorem theorem6_iii_mean (lam : ℝ) (h1 : 1 < lam) :
    (fun N => expect lam N fun x => (R x : ℝ)) ~[atTop]
      fun N => Real.Gamma (1 - 1 / lam) * (N : ℝ) ^ (1 / lam) := by
  sorry -- statement

/-- Theorem 7 (i), `0 < λ < 1/2`: `E[I^(N)] → 0`. -/
theorem theorem7_i_below (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1 / 2) :
    Tendsto (fun N => expect lam N fun x => (I x : ℝ)) atTop (𝓝 0) := by
  sorry -- statement

/-- Theorem 7 (i), `λ = 1/2`: `E[I^(N)] → 1`. -/
theorem theorem7_i_at :
    Tendsto (fun N => expect (1 / 2) N fun x => (I x : ℝ)) atTop (𝓝 1) := by
  sorry -- statement

/-- Theorem 7 (i), `1/2 < λ < 1`: `E[I^(N)] ∼ ½ Γ(1 + 1/λ) N^{2-1/λ}`. -/
theorem theorem7_i_above (lam : ℝ) (h0 : 1 / 2 < lam) (h1 : lam < 1) :
    (fun N => expect lam N fun x => (I x : ℝ)) ~[atTop]
      fun N => 1 / 2 * Real.Gamma (1 + 1 / lam) * (N : ℝ) ^ (2 - 1 / lam) := by
  sorry -- statement

/-- Theorem 7 (ii), `λ = 1`: the convergence of Theorem 4 (ii) (display (5), corrected) holds in
`L^p` for every `p ≥ 1`. -/
theorem theorem7_ii_lp (p : ℝ) (hp : 1 ≤ p) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) = infectedCriticalMeasure ∧
      ConvInLp p (fun N => lawOf 1 N fun x => (I x : ℝ) / N) μ := by
  sorry -- statement

/-- Theorem 7 (ii), `λ = 1`: `E[I^(N)] ∼ (1 - ln 2) N`. -/
theorem theorem7_ii_mean :
    (fun N => expect 1 N fun x => (I x : ℝ)) ~[atTop] fun N => (1 - Real.log 2) * N := by
  sorry -- statement

/-- Theorem 7 (iii), `λ > 1`, corrected: for `p ≥ 1`, the convergence (6) holds in `L^p` if and
only if `p < min(λ, λ/(λ - 1))`. The paper prints `p < λ`, which differs for `λ > 2`: with
probability `1/(λN + 1)` the infected individual recovers first, and then
`(N - I^(N)) / N^{1/λ} = N^{1-1/λ}`. -/
theorem theorem7_iii_lp (lam : ℝ) (h1 : 1 < lam) (p : ℝ) (hp : 1 ≤ p) :
    ConvInLp p (fun N => lawOf lam N fun x => ((N : ℝ) - I x) / (N : ℝ) ^ (1 / lam))
      (expOfPowExpLaw lam) ↔ p < min lam (lam / (lam - 1)) := by
  sorry -- statement

/-- Theorem 7 (iii), `λ > 1`, corrected: `N - E[I^(N)] = Γ(1 - 1/λ) N^{1/λ} + o(N^{1/λ})`. The
paper prints the constant `1/Γ(1 - 1/λ)`. -/
theorem theorem7_iii_mean (lam : ℝ) (h1 : 1 < lam) :
    (fun N : ℕ => (N : ℝ) - (expect lam N fun x => (I x : ℝ)) -
        Real.Gamma (1 - 1 / lam) * (N : ℝ) ^ (1 / lam)) =o[atTop]
      fun N => (N : ℝ) ^ (1 / lam) := by
  sorry -- statement

/-! ## The other numbered results

They are stated on the clock model (`clockMeasure`, `sigma`, `rho`, `sbar`, `rProc`,
`mergePath`), on a Yule process built from its individuals' lifetimes (`yuleMeasure`,
`yuleProc`), on the Poisson process (`poissonProc`), or on explicit laws. -/

/-- Theorem 1.1, in the jump-chain encoding: the successive states
`(s, i, r) = (𝒮_N(T_n), N + 2 - 𝒮_N(T_n) - ℛ(T_n), ℛ(T_n))` of the merged clock model, padded by
the absorbing state after the stopping time, up to step `2N`, have the law of the jump chain
started from `(N, 1, 1)`: for every sequence of states `w`, the probability that the merged process
follows `w 0, …, w (2N)` is the probability of that path under `step`. (The paper states the
equality in law of `(𝒮_N(T_i), ℛ(T_i))` and the continuous-time process at its jump times.) -/
theorem theorem1_1 (lam : ℝ) (h0 : 0 < lam) (N : ℕ) (hN : 1 ≤ N) (w : ℕ → State) :
    clockMeasure {ω | ∀ n ≤ 2 * N, mergePath lam N n ω = w n} =
      (if w 0 = (N, 1, 1) then 1 else 0) *
        ∏ n ∈ Finset.range (2 * N), step lam (w n) (w (n + 1)) := by
  sorry -- statement

/-- Proposition 1.2 (i): the event `E_ext^N` coincides up to a null set (the paper says: is the same event) with
`{𝒮̄_N(t) ≥ ℛ(t) - 1 for every 0 ≤ t ≤ σ_N(N)}`; in particular their probabilities agree. -/
theorem proposition1_2_i (lam : ℝ) (h0 : 0 < lam) (N : ℕ) (hN : 1 ≤ N) :
    {ω | S (mergeFinal lam N ω) = 0} =ᵐ[clockMeasure]
      {ω | ∀ t ∈ Set.Icc 0 (sigma lam N N ω), rProc t ω ≤ sbar lam N t ω + 1} ∧
    prob lam N Eext =
      clockMeasure.real {ω | ∀ t ∈ Set.Icc 0 (sigma lam N N ω), rProc t ω ≤ sbar lam N t ω + 1} :=
  by sorry -- statement

/-- Proposition 1.2 (ii) (almost surely): on `E_ext^N`, the last susceptible individual is infected at time
`σ_N(N)` (the process stops then), and `S^(N) = 0`, `I^(N) = N + 2 - ℛ(σ_N(N))`,
`R^(N) = ℛ(σ_N(N))`. -/
theorem proposition1_2_ii (lam : ℝ) (h0 : 0 < lam) (N : ℕ) (hN : 1 ≤ N) :
    ∀ᵐ ω ∂clockMeasure, S (mergeFinal lam N ω) = 0 →
      stopTime lam N ω = sigma lam N N ω ∧
      I (mergeFinal lam N ω) = N + 2 - rProc (sigma lam N N ω) ω ∧
      R (mergeFinal lam N ω) = rProc (sigma lam N N ω) ω := by
  sorry -- statement

/-- Proposition 1.2 (iii) (almost surely): off `E_ext^N`, the last infected individual recovers at time
`T = inf {t ≥ 0 : 𝒮̄_N(t) < ℛ(t) - 1}`, and `S^(N) = 𝒮_N(T) = N + 2 - ℛ(T)`, `I^(N) = 0`,
`R^(N) = ℛ(T)`; moreover, if `T > t` then `𝒮_N(ρ(N)) ≤ S^(N) ≤ 𝒮_N(t)`. -/
theorem proposition1_2_iii (lam : ℝ) (h0 : 0 < lam) (N : ℕ) (hN : 1 ≤ N) :
    ∀ᵐ ω ∂clockMeasure, S (mergeFinal lam N ω) ≠ 0 →
      stopTime lam N ω = sInf {t : ℝ | 0 ≤ t ∧ sbar lam N t ω + 1 < rProc t ω} ∧
      S (mergeFinal lam N ω) = sN lam N (stopTime lam N ω) ω ∧
      S (mergeFinal lam N ω) = N + 2 - rProc (stopTime lam N ω) ω ∧
      I (mergeFinal lam N ω) = 0 ∧
      R (mergeFinal lam N ω) = rProc (stopTime lam N ω) ω ∧
      ∀ t : ℝ, 0 ≤ t → t < stopTime lam N ω →
        sN lam N (rho N ω) ω ≤ S (mergeFinal lam N ω) ∧
          S (mergeFinal lam N ω) ≤ sN lam N t ω := by
  sorry -- statement

/-- Proposition 1.2 (iv): almost surely, `R^(N) ≤ ℛ(σ_N(N))`. -/
theorem proposition1_2_iv (lam : ℝ) (h0 : 0 < lam) (N : ℕ) (hN : 1 ≤ N) :
    ∀ᵐ ω ∂clockMeasure, R (mergeFinal lam N ω) ≤ rProc (sigma lam N N ω) ω := by
  sorry -- statement

/-- Proposition 1.3 (i): the gaps `J_i - J_{i-1}` (`i ≥ 1`) between the birth times of a Yule
process of parameter `λ` are independent, and `J_i - J_{i-1}` has law `Exp(λ i)` (`HasLaw`: it is
almost everywhere measurable and its image measure is `Exp(λ i)`). -/
theorem proposition1_3_i (lam : ℝ) (h0 : 0 < lam) :
    iIndepFun (fun i ω => yuleJump ω (i + 1) - yuleJump ω i) (yuleMeasure lam) ∧
      ∀ i : ℕ, HasLaw (fun ω => yuleJump ω (i + 1) - yuleJump ω i)
        (expMeasure (lam * (i + 1))) (yuleMeasure lam) := by
  sorry -- statement

/-- Proposition 1.3 (ii): `P(Y_t = k) = e^{-λt} (1 - e^{-λt})^{k-1}` for `t ≥ 0`, `k ≥ 1`. -/
theorem proposition1_3_ii (lam : ℝ) (h0 : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (k : ℕ) (hk : 1 ≤ k) :
    (yuleMeasure lam).real {ω | yuleProc ω t = k} =
      Real.exp (-lam * t) * (1 - Real.exp (-lam * t)) ^ (k - 1) := by
  sorry -- statement

/-- Proposition 1.3 (iii): `e^{-λt} Y_t` converges almost surely as `t → ∞` to the terminal
value `ℰ`, which has law `Exp(1)` (`HasLaw`, as in (i)). -/
theorem proposition1_3_iii (lam : ℝ) (h0 : 0 < lam) :
    (∀ᵐ ω ∂yuleMeasure lam,
      Tendsto (fun t : ℝ => Real.exp (-lam * t) * yuleProc ω t) atTop
        (𝓝 (yuleTerminal lam ω))) ∧
      HasLaw (yuleTerminal lam) (expMeasure 1) (yuleMeasure lam) := by
  sorry -- statement

/-- Proposition 1.4 (Kendall): with `ℰ` the terminal value of the Yule process `Y`, for every
`0 < t_1 < ⋯ < t_k`, integers `n_i ≥ 1` and Borel `B ⊆ ℝ` (the paper takes `B ⊂ [0, ∞]`; `ℰ` is finite almost
surely),
`P(Y_{log(1 + t_i/ℰ)/λ} = n_i for every i, ℰ ∈ B) = P(ℰ ∈ B) P(𝒫_{t_i} = n_i - 1 for every i)`,
where `𝒫` is a Poisson process of intensity `1` started from `0`. -/
theorem proposition1_4 (lam : ℝ) (h0 : 0 < lam) (k : ℕ) (t : Fin k → ℝ) (ht0 : ∀ i, 0 < t i)
    (ht : StrictMono t) (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) (B : Set ℝ) (hB : MeasurableSet B) :
    (yuleMeasure lam).real {ω | (∀ i, yuleProc ω
        (1 / lam * Real.log (1 + t i / yuleTerminal lam ω)) = n i) ∧ yuleTerminal lam ω ∈ B} =
      (yuleMeasure lam).real {ω | yuleTerminal lam ω ∈ B} *
        poissonGapMeasure.real {ω | ∀ i, poissonProc ω (t i) = n i - 1} := by
  sorry -- statement

/-- Lemma 2.1: `P(σ_N(N) < ρ(N) and 𝒮̄_N(t) < ℛ(t) - 1 for some 0 ≤ t ≤ σ_N(N)) → 0`. -/
theorem lemma2_1 (lam : ℝ) (h0 : 0 < lam) :
    Tendsto (fun N => clockMeasure.real {ω | sigma lam N N ω < rho N ω ∧
      ∃ t ∈ Set.Icc 0 (sigma lam N N ω), sbar lam N t ω + 1 < rProc t ω}) atTop (𝓝 0) := by
  sorry -- statement

/-- Lemma 3.1: there is `C > 0` such that for every `N ≥ 1`,
`P(𝒮̄_N(t) < ℛ(t) - 1 for some t ∈ [ρ(2), min(ρ(N) - 1/ln N, σ_N(N))]) ≤ C / N²`. (At `N = 1`,
the paper leaves `1/ln 1` undefined; Lean's `1 / ln 1 = 0` makes the interval
`[ρ(2), min(ρ(1), σ_1(1))]`, which is empty almost surely, since `ρ(1) < ρ(2)` almost surely.) -/
theorem lemma3_1 (lam : ℝ) (h0 : 0 < lam) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      clockMeasure.real {ω | ∃ t ∈ Set.Icc (rho 2 ω)
          (min (rho N ω - 1 / Real.log N) (sigma lam N N ω)),
        sbar lam N t ω + 1 < rProc t ω} ≤ C / (N : ℝ) ^ 2 := by
  sorry -- statement

/-- The law of `τ_N`, the `N`-th jump time of a Poisson process of intensity `1`: the sum of
`N` independent `Exp(1)` variables, that is, `Gamma(N, 1)` (shape `N`, rate `1`). It is used for
`N ≥ 1` only (Mathlib's `gammaMeasure 0 1` is the zero measure, not `δ₀`). -/
noncomputable def tauLaw (N : ℕ) : Measure ℝ := gammaMeasure N 1

/-- Lemma 4.2 (i): for `N ≥ 1`, `P(τ_N / N ≥ x) ≤ exp(-N (x - 1 - ln x))` when `x ≥ 1`, and
`P(τ_N / N ≤ x) ≤ exp(-N (x - 1 - ln x))` when `x ∈ (0, 1)`. -/
theorem lemma4_2_i (N : ℕ) (hN : 1 ≤ N) :
    (∀ x : ℝ, 1 ≤ x → (tauLaw N).real {y | x ≤ y / N} ≤ Real.exp (-N * (x - 1 - Real.log x))) ∧
      ∀ x : ℝ, 0 < x → x < 1 →
        (tauLaw N).real {y | y / N ≤ x} ≤ Real.exp (-N * (x - 1 - Real.log x)) := by
  sorry -- statement

/-- Lemma 4.2 (ii): `P(|τ_N - N| > N^{3/4}) = oe(N)`. -/
theorem lemma4_2_ii :
    IsOe fun N => (tauLaw N).real {y | (N : ℝ) ^ (3 / 4 : ℝ) < |y - N|} := by
  sorry -- statement

/-- Lemma 4.2 (iii): for every `η > 0` there is `C > 0` such that
`P(𝒫_{(1 + N^{-η}) i} < i) ≤ exp(-C i N^{-2η})` for every `i, N ≥ 1`, where `𝒫_s` has the
Poisson law of parameter `s`. -/
theorem lemma4_2_iii (η : ℝ) (hη : 0 < η) :
    ∃ C > 0, ∀ i N : ℕ, 1 ≤ i → 1 ≤ N →
      (poissonMeasure (Real.toNNReal ((1 + (N : ℝ) ^ (-η)) * i))).real {m | m < i} ≤
        Real.exp (-C * i * (N : ℝ) ^ (-2 * η)) := by
  sorry -- statement

/-- Lemma 4.2 (iv): for every `η ∈ (0, 1)` there is `C > 0` such that
`P(τ_N ≤ N^η ℰ) ≤ exp(-C N^{1-η})` for every `N ≥ 1`, where `ℰ` is an `Exp(1)` variable
independent of `τ_N`. -/
theorem lemma4_2_iv (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      ((tauLaw N).prod (expMeasure 1)).real {z | z.1 ≤ (N : ℝ) ^ η * z.2} ≤
        Real.exp (-C * (N : ℝ) ^ (1 - η)) := by
  sorry -- statement

/-- Lemma 4.2 (v): for every `r ≥ 1` there is `c_r > 0` such that
`E[(1 + 𝒫_s)^r] ≤ c_r (1 + s^r)` for every `s ≥ 0`, where `𝒫_s` has the Poisson law of
parameter `s` (the expectation being finite). -/
theorem lemma4_2_v (r : ℝ) (hr : 1 ≤ r) :
    ∃ c > 0, ∀ s : ℝ≥0,
      Integrable (fun m : ℕ => (1 + (m : ℝ)) ^ r) (poissonMeasure s) ∧
        ∫ m, (1 + (m : ℝ)) ^ r ∂poissonMeasure s ≤ c * (1 + (s : ℝ) ^ r) := by
  sorry -- statement

/-- The law of the pair `(ℰ, ℰ̄)` of independent `Exp(1)` variables of Lemma 4.3. -/
noncomputable def pairLaw : Measure (ℝ × ℝ) := (expMeasure 1).prod (expMeasure 1)

/-- The event `(1 + a/ℰ̄)^{1/λ} < 1 + b/ℰ` of Lemma 4.3, for `z = (ℰ, ℰ̄)`. -/
def eventUV (lam a b : ℝ) : Set (ℝ × ℝ) :=
  {z | (1 + a / z.2) ^ (1 / lam) < 1 + b / z.1}

/-- Lemma 4.3 (i): for `λ ∈ (0, 1)` and positive `a_N ∼ N`, `b_N ∼ N`,
`P((1 + a_N/ℰ̄)^{1/λ} < 1 + b_N/ℰ) ∼ Γ(1 + 1/λ) / N^{1/λ - 1}`. -/
theorem lemma4_3_i (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (a b : ℕ → ℝ) (ha : ∀ N, 0 < a N)
    (hb : ∀ N, 0 < b N) (haN : a ~[atTop] fun N => (N : ℝ)) (hbN : b ~[atTop] fun N => (N : ℝ)) :
    (fun N => pairLaw.real (eventUV lam (a N) (b N))) ~[atTop]
      fun N => Real.Gamma (1 + 1 / lam) / (N : ℝ) ^ (1 / lam - 1) := by
  sorry -- statement

/-- Lemma 4.3 (ii): under the same assumptions, conditionally on the event of (i), the variable
`1 + ℰ/b_N - (ℰ/b_N) (1 + a_N/ℰ̄)^{1/λ}` converges in distribution to the uniform law on
`[0, 1]`, and also in `L^1`. -/
theorem lemma4_3_ii (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (a b : ℕ → ℝ) (ha : ∀ N, 0 < a N)
    (hb : ∀ N, 0 < b N) (haN : a ~[atTop] fun N => (N : ℝ)) (hbN : b ~[atTop] fun N => (N : ℝ)) :
    ∃ (μs : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ),
      (∀ N, (μs N : Measure ℝ) = (pairLaw[|eventUV lam (a N) (b N)]).map
        (fun z => 1 + z.1 / b N - z.1 / b N * (1 + a N / z.2) ^ (1 / lam))) ∧
      (μ : Measure ℝ) = volume.restrict (Set.Icc 0 1) ∧ ConvInLp 1 μs μ := by
  sorry -- statement

/-- Lemma 4.3 (iii): under the same assumptions,
`P((1 + b_N/ℰ) e^{-1/ln N} ≤ (1 + a_N/ℰ̄)^{1/λ} ≤ 1 + b_N/ℰ) = o(N^{1 - 1/λ})`. -/
theorem lemma4_3_iii (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (a b : ℕ → ℝ)
    (ha : ∀ N, 0 < a N) (hb : ∀ N, 0 < b N) (haN : a ~[atTop] fun N => (N : ℝ))
    (hbN : b ~[atTop] fun N => (N : ℝ)) :
    (fun N => pairLaw.real {z | (1 + b N / z.1) * Real.exp (-1 / Real.log N) ≤
        (1 + a N / z.2) ^ (1 / lam) ∧ (1 + a N / z.2) ^ (1 / lam) ≤ 1 + b N / z.1}) =o[atTop]
      fun N => (N : ℝ) ^ (1 - 1 / lam) := by
  sorry -- statement

/-- Corollary 4.4: for `λ ∈ (0, 1)`, `P(σ_N(N) < ρ(N)) ∼ Γ(1 + 1/λ) / N^{1/λ - 1}`. -/
theorem corollary4_4 (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    (fun N => clockMeasure.real {ω | sigma lam N N ω < rho N ω}) ~[atTop]
      fun N => Real.Gamma (1 + 1 / lam) / (N : ℝ) ^ (1 / lam - 1) := by
  sorry -- statement

/-- Lemma 4.5: for `λ ∈ (0, 1)`, `P(σ_N(N) < ρ(N), σ_N(1) > ρ(1)) = o(N^{1 - 1/λ})`. -/
theorem lemma4_5 (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    (fun N => clockMeasure.real {ω | sigma lam N N ω < rho N ω ∧ rho 1 ω < sigma lam N 1 ω})
      =o[atTop] fun N => (N : ℝ) ^ (1 - 1 / lam) := by
  sorry -- statement

end ChaseEscape
