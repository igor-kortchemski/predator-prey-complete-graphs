module

public import ChaseEscape.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import ChaseEscape.Proofs

/-!
# Main results: Theorems 1 to 7

The final state `(S^(N), I^(N), R^(N))` of the chase-escape process on `K_{N+2}` with infection
rate `λ` (`ChaseEscape.final`). Convergences in distribution are weak convergences of laws
(`ConvInDist`); "the convergence holds in `L^p`" is `ConvInLp`. Theorems 4 (ii), 6 (iii) and
7 (iii) are stated in corrected form (see their docstrings).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal

namespace ChaseEscape

/-! ## Theorem 1 -/

/-- Theorem 1, `λ ∈ (0, 1)`: `P(E_ext^N) → 0`. -/
theorem theorem1_subcritical (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    Tendsto (fun N => prob lam N Eext) atTop (𝓝 0) := by
  exact ChaseEscape.Thm.theorem1_subcritical_of lam h0 h1 ChaseEscape.Est.lemma2_1_proof

/-- Theorem 1, `λ = 1`: `P(E_ext^N) → 1/2`. -/
theorem theorem1_critical :
    Tendsto (fun N => prob 1 N Eext) atTop (𝓝 (1 / 2)) := by
  exact ChaseEscape.Thm.theorem1_critical_of ChaseEscape.Est.lemma2_1_proof

/-- Theorem 1, `λ > 1`: `P(E_ext^N) → 1`. -/
theorem theorem1_supercritical (lam : ℝ) (h1 : 1 < lam) :
    Tendsto (fun N => prob lam N Eext) atTop (𝓝 1) := by
  exact ChaseEscape.Thm.theorem1_supercritical_of lam h1 ChaseEscape.Est.lemma2_1_proof

/-! ## Theorem 2 -/

/-- Theorem 2 (i), `λ ∈ (0, 1)`: `S^(N) / N^{1-λ} → Exp(1)^λ` in distribution (display (1)). -/
theorem theorem2_i (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    ConvInDist (fun N => lawOf lam N fun x => (S x : ℝ) / (N : ℝ) ^ (1 - lam))
      (powExpLaw lam) := by
  exact ChaseEscape.Thm.theorem2_i_proof lam h0 h1

/-- Theorem 2 (ii), `λ = 1`: for every `i ≥ 0`, `P(S^(N) = i) → 1/2^{i+1}`. -/
theorem theorem2_ii (i : ℕ) :
    Tendsto (fun N => prob 1 N {x | S x = i}) atTop (𝓝 (1 / 2 ^ (i + 1))) := by
  exact ChaseEscape.Thm.theorem2_ii_proof i

/-- Theorem 2 (iii), `λ > 1`: `S^(N) → 0` in probability. -/
theorem theorem2_iii (lam : ℝ) (h1 : 1 < lam) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => prob lam N {x | ε ≤ |(S x : ℝ)|}) atTop (𝓝 0) := by
  exact ChaseEscape.Dn.theorem2_iii_proof lam h1 ε hε

/-! ## Theorem 3 -/

/-- Theorem 3 (i), `λ ∈ (0, 1)`: `(N - R^(N)) / N^{1-λ} → Exp(1)^λ` in distribution
(display (2)). -/
theorem theorem3_i (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    ConvInDist (fun N => lawOf lam N fun x => ((N : ℝ) - R x) / (N : ℝ) ^ (1 - lam))
      (powExpLaw lam) := by
  exact ChaseEscape.Thm.theorem3_i_proof lam h0 h1

/-- Theorem 3 (ii), `λ = 1`: `R^(N) / N → ½ δ₁ + (1 + x)⁻² 𝟙_{[0,1]}(x) dx` in distribution
(display (3)); in particular that measure is a probability measure. -/
theorem theorem3_ii :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) = recoveredCriticalMeasure ∧
      ConvInDist (fun N => lawOf 1 N fun x => (R x : ℝ) / N) μ := by
  exact ChaseEscape.Thm.theorem3_ii_proof

/-- Theorem 3 (iii), `λ > 1`: `R^(N) / N^{1/λ} → Exp(Exp(1)^{1/λ})` in distribution
(display (4)). -/
theorem theorem3_iii (lam : ℝ) (h1 : 1 < lam) :
    ConvInDist (fun N => lawOf lam N fun x => (R x : ℝ) / (N : ℝ) ^ (1 / lam))
      (expOfPowExpLaw lam) := by
  exact ChaseEscape.Thm.theorem3_iii_proof lam h1

/-! ## Theorem 4 -/

/-- Theorem 4 (i), `λ ∈ (0, 1)`: `I^(N) → 0` in probability. -/
theorem theorem4_i (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => prob lam N {x | ε ≤ |(I x : ℝ)|}) atTop (𝓝 0) := by
  exact ChaseEscape.Thm.theorem4_i_proof lam h0 h1 ε hε

/-- Theorem 4 (ii), `λ = 1`, corrected: `I^(N) / N → ½ δ₀ + (2 - x)⁻² 𝟙_{[0,1]}(x) dx` in
distribution. The paper's display (5) gives only the density part, whose total mass is `1/2`:
the atom at `0` carries the event that the infection dies out. -/
theorem theorem4_ii :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) = infectedCriticalMeasure ∧
      ConvInDist (fun N => lawOf 1 N fun x => (I x : ℝ) / N) μ := by
  exact ChaseEscape.Thm.theorem4_ii_proof

/-- Theorem 4 (iii), `λ > 1`: `(N - I^(N)) / N^{1/λ} → Exp(Exp(1)^{1/λ})` in distribution
(display (6)). -/
theorem theorem4_iii (lam : ℝ) (h1 : 1 < lam) :
    ConvInDist (fun N => lawOf lam N fun x => ((N : ℝ) - I x) / (N : ℝ) ^ (1 / lam))
      (expOfPowExpLaw lam) := by
  exact ChaseEscape.Thm.theorem4_iii_proof lam h1

/-! ## Theorem 5 -/

/-- Theorem 5 (i), `λ ∈ (0, 1)`: the convergence (1) holds in `L^p` for `1 ≤ p < 1/λ`. -/
theorem theorem5_i_lp (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (p : ℝ) (hp1 : 1 ≤ p)
    (hp : p < 1 / lam) :
    ConvInLp p (fun N => lawOf lam N fun x => (S x : ℝ) / (N : ℝ) ^ (1 - lam))
      (powExpLaw lam) := by
  exact ChaseEscape.Thm.theorem5_i_lp_proof lam h0 h1 p hp1 hp

/-- Theorem 5 (i), `λ ∈ (0, 1)`: `E[S^(N)] ∼ N^{1-λ} Γ(λ + 1)`. -/
theorem theorem5_i_mean (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    (fun N => expect lam N fun x => (S x : ℝ)) ~[atTop]
      fun N => (N : ℝ) ^ (1 - lam) * Real.Gamma (lam + 1) := by
  exact ChaseEscape.Thm.theorem5_i_mean_proof lam h0 h1

/-- Theorem 5 (i), `λ ∈ (0, 1)`: the convergence (1) does not hold in `L^{1/λ}`. -/
theorem theorem5_i_not_lp (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    ¬ ConvInLp (1 / lam) (fun N => lawOf lam N fun x => (S x : ℝ) / (N : ℝ) ^ (1 - lam))
      (powExpLaw lam) := by
  exact ChaseEscape.Thm.theorem5_i_not_lp_proof lam h0 h1

/-- Theorem 5 (i), `λ ∈ (0, 1)`: `E[(S^(N) / N^{1-λ})^{1/λ}] → 1 + 1/λ`. -/
theorem theorem5_i_moment_crit (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    Tendsto (fun N => expect lam N fun x => ((S x : ℝ) / (N : ℝ) ^ (1 - lam)) ^ (1 / lam))
      atTop (𝓝 (1 + 1 / lam)) := by
  exact ChaseEscape.Thm.theorem5_i_moment_crit_proof lam h0 h1

/-- Theorem 5 (i), `λ ∈ (0, 1)`: for `p > 1/λ`, `E[(S^(N) / N^{1-λ})^p] ∼ N^{pλ-1} / λ`. -/
theorem theorem5_i_moment_large (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (p : ℝ)
    (hp : 1 / lam < p) :
    (fun N => expect lam N fun x => ((S x : ℝ) / (N : ℝ) ^ (1 - lam)) ^ p) ~[atTop]
      fun N => (N : ℝ) ^ (p * lam - 1) / lam := by
  exact ChaseEscape.Thm.theorem5_i_moment_large_proof lam h0 h1 p hp

/-- Theorem 5 (ii), `λ = 1`: `E[S^(N)] → 2`. -/
theorem theorem5_ii_mean :
    Tendsto (fun N => expect 1 N fun x => (S x : ℝ)) atTop (𝓝 2) := by
  exact ChaseEscape.Thm.theorem5_ii_mean_proof

/-- Theorem 5 (ii), `λ = 1`: for `p > 1`, `E[(S^(N))^p] ∼ N^{p-1}`. -/
theorem theorem5_ii_moment (p : ℝ) (hp : 1 < p) :
    (fun N => expect 1 N fun x => (S x : ℝ) ^ p) ~[atTop] fun N => (N : ℝ) ^ (p - 1) := by
  exact ChaseEscape.Thm.theorem5_ii_moment_proof p hp

/-- Theorem 5 (iii), `λ > 1`: for `p ≥ 1`, `E[(S^(N))^p] ∼ N^{p-1} / λ`. -/
theorem theorem5_iii_moment (lam : ℝ) (h1 : 1 < lam) (p : ℝ) (hp : 1 ≤ p) :
    (fun N => expect lam N fun x => (S x : ℝ) ^ p) ~[atTop]
      fun N => (N : ℝ) ^ (p - 1) / lam := by
  exact ChaseEscape.Thm.theorem5_iii_moment_proof lam h1 p hp

/-- Theorem 5 (iii), `λ > 1`: `E[S^(N)] → 1/λ`. -/
theorem theorem5_iii_mean (lam : ℝ) (h1 : 1 < lam) :
    Tendsto (fun N => expect lam N fun x => (S x : ℝ)) atTop (𝓝 (1 / lam)) := by
  exact ChaseEscape.Thm.theorem5_iii_mean_proof lam h1

/-! ## Theorem 6 -/

/-- Theorem 6 (i), `0 < λ < (√5 - 1)/2`: `N - E[R^(N)] ∼ Γ(λ + 1) N^{1-λ}`. -/
theorem theorem6_i_below (lam : ℝ) (h0 : 0 < lam) (h1 : lam < goldenThreshold) :
    (fun N : ℕ => (N : ℝ) - expect lam N fun x => (R x : ℝ)) ~[atTop]
      fun N => Real.Gamma (lam + 1) * (N : ℝ) ^ (1 - lam) := by
  exact ChaseEscape.Thm.theorem6_i_below_proof lam h0 h1

/-- Theorem 6 (i), `λ = (√5 - 1)/2`:
`N - E[R^(N)] ∼ (½ Γ(1 + 1/λ) + Γ(λ + 1)) N^{(3-√5)/2}`. -/
theorem theorem6_i_at :
    (fun N : ℕ => (N : ℝ) - expect goldenThreshold N fun x => (R x : ℝ)) ~[atTop]
      fun N => (1 / 2 * Real.Gamma (1 + 1 / goldenThreshold) +
        Real.Gamma (goldenThreshold + 1)) * (N : ℝ) ^ ((3 - Real.sqrt 5) / 2) := by
  exact ChaseEscape.Thm.theorem6_i_at_proof

/-- Theorem 6 (i), `(√5 - 1)/2 < λ < 1`: `N - E[R^(N)] ∼ ½ Γ(1 + 1/λ) N^{2-1/λ}`. -/
theorem theorem6_i_above (lam : ℝ) (h0 : goldenThreshold < lam) (h1 : lam < 1) :
    (fun N : ℕ => (N : ℝ) - expect lam N fun x => (R x : ℝ)) ~[atTop]
      fun N => 1 / 2 * Real.Gamma (1 + 1 / lam) * (N : ℝ) ^ (2 - 1 / lam) := by
  exact ChaseEscape.Thm.theorem6_i_above_proof lam h0 h1

/-- Theorem 6 (i), `λ ∈ (0, 1)`: the convergence (2) holds in `L^1` if and only if
`λ < (√5 - 1)/2`. -/
theorem theorem6_i_lp (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    ConvInLp 1 (fun N => lawOf lam N fun x => ((N : ℝ) - R x) / (N : ℝ) ^ (1 - lam))
      (powExpLaw lam) ↔ lam < goldenThreshold := by
  exact ChaseEscape.Thm.theorem6_i_lp_proof lam h0 h1

/-- Theorem 6 (ii), `λ = 1`: the convergence (3) holds in `L^p` for every `p ≥ 1`. -/
theorem theorem6_ii_lp (p : ℝ) (hp : 1 ≤ p) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) = recoveredCriticalMeasure ∧
      ConvInLp p (fun N => lawOf 1 N fun x => (R x : ℝ) / N) μ := by
  exact ChaseEscape.Thm.theorem6_ii_lp_proof p hp

/-- Theorem 6 (ii), `λ = 1`: `E[R^(N)] ∼ ln(2) N`. -/
theorem theorem6_ii_mean :
    (fun N => expect 1 N fun x => (R x : ℝ)) ~[atTop] fun N => Real.log 2 * N := by
  exact ChaseEscape.Thm.theorem6_ii_mean_proof

/-- Theorem 6 (iii), `λ > 1`: for `p ≥ 1`, the convergence (4) holds in `L^p` if and only if
`p < λ`. -/
theorem theorem6_iii_lp (lam : ℝ) (h1 : 1 < lam) (p : ℝ) (hp : 1 ≤ p) :
    ConvInLp p (fun N => lawOf lam N fun x => (R x : ℝ) / (N : ℝ) ^ (1 / lam))
      (expOfPowExpLaw lam) ↔ p < lam := by
  exact ChaseEscape.Thm.theorem6_iii_lp_proof lam h1 p hp

/-- Theorem 6 (iii), `λ > 1`, corrected: `E[R^(N)] ∼ Γ(1 - 1/λ) N^{1/λ}`. The paper prints the
constant `1/Γ(1 - 1/λ)`; the mean of the limit law `Exp(Exp(1)^{1/λ})` is `Γ(1 - 1/λ)`. -/
theorem theorem6_iii_mean (lam : ℝ) (h1 : 1 < lam) :
    (fun N => expect lam N fun x => (R x : ℝ)) ~[atTop]
      fun N => Real.Gamma (1 - 1 / lam) * (N : ℝ) ^ (1 / lam) := by
  exact ChaseEscape.Thm.theorem6_iii_mean_proof lam h1

/-! ## Theorem 7 -/

/-- Theorem 7 (i), `0 < λ < 1/2`: `E[I^(N)] → 0`. -/
theorem theorem7_i_below (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1 / 2) :
    Tendsto (fun N => expect lam N fun x => (I x : ℝ)) atTop (𝓝 0) := by
  exact ChaseEscape.Thm.theorem7_i_below_proof lam h0 h1

/-- Theorem 7 (i), `λ = 1/2`: `E[I^(N)] → 1`. -/
theorem theorem7_i_at :
    Tendsto (fun N => expect (1 / 2) N fun x => (I x : ℝ)) atTop (𝓝 1) := by
  exact ChaseEscape.Thm.theorem7_i_at_proof

/-- Theorem 7 (i), `1/2 < λ < 1`: `E[I^(N)] ∼ ½ Γ(1 + 1/λ) N^{2-1/λ}`. -/
theorem theorem7_i_above (lam : ℝ) (h0 : 1 / 2 < lam) (h1 : lam < 1) :
    (fun N => expect lam N fun x => (I x : ℝ)) ~[atTop]
      fun N => 1 / 2 * Real.Gamma (1 + 1 / lam) * (N : ℝ) ^ (2 - 1 / lam) := by
  exact ChaseEscape.Thm.theorem7_i_above_proof lam h0 h1

/-- Theorem 7 (ii), `λ = 1`: the convergence of Theorem 4 (ii) (display (5), corrected) holds in
`L^p` for every `p ≥ 1`. -/
theorem theorem7_ii_lp (p : ℝ) (hp : 1 ≤ p) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) = infectedCriticalMeasure ∧
      ConvInLp p (fun N => lawOf 1 N fun x => (I x : ℝ) / N) μ := by
  exact ChaseEscape.Thm.theorem7_ii_lp_proof p hp

/-- Theorem 7 (ii), `λ = 1`: `E[I^(N)] ∼ (1 - ln 2) N`. -/
theorem theorem7_ii_mean :
    (fun N => expect 1 N fun x => (I x : ℝ)) ~[atTop] fun N => (1 - Real.log 2) * N := by
  exact ChaseEscape.Thm.theorem7_ii_mean_proof

/-- Theorem 7 (iii), `λ > 1`, corrected: for `p ≥ 1`, the convergence (6) holds in `L^p` if and
only if `p < min(λ, λ/(λ - 1))`. The paper prints `p < λ`, which differs for `λ > 2`: with
probability `1/(λN + 1)` the infected individual recovers first, and then
`(N - I^(N)) / N^{1/λ} = N^{1-1/λ}`. -/
theorem theorem7_iii_lp (lam : ℝ) (h1 : 1 < lam) (p : ℝ) (hp : 1 ≤ p) :
    ConvInLp p (fun N => lawOf lam N fun x => ((N : ℝ) - I x) / (N : ℝ) ^ (1 / lam))
      (expOfPowExpLaw lam) ↔ p < min lam (lam / (lam - 1)) := by
  exact ChaseEscape.Thm.theorem7_iii_lp_proof lam h1 p hp

/-- Theorem 7 (iii), `λ > 1`, corrected: `N - E[I^(N)] = Γ(1 - 1/λ) N^{1/λ} + o(N^{1/λ})`. The
paper prints the constant `1/Γ(1 - 1/λ)`. -/
theorem theorem7_iii_mean (lam : ℝ) (h1 : 1 < lam) :
    (fun N : ℕ => (N : ℝ) - (expect lam N fun x => (I x : ℝ)) -
        Real.Gamma (1 - 1 / lam) * (N : ℝ) ^ (1 / lam)) =o[atTop]
      fun N => (N : ℝ) ^ (1 / lam) := by
  exact ChaseEscape.Thm.theorem7_iii_mean_proof_of lam h1 (ChaseEscape.Thm.theorem6_iii_mean_proof lam h1) (ChaseEscape.Thm.theorem5_iii_mean_proof lam h1)

end ChaseEscape
