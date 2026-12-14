module

public import ChaseEscape.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw

/-!
# Weak-convergence wrappers

Continuous mapping and the difference form of Slutsky's theorem, translated between random
variables with prescribed laws and the law-level `ConvInDist` predicate.  A final wrapper
identifies real probability laws from their cumulative distribution functions.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ChaseEscape.WeakWrappers

/-- Continuous images preserve law-level convergence in distribution. -/
theorem convInDist_map {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : ConvInDist μs μ) {f : ℝ → ℝ} (hf : Continuous f) :
    ConvInDist (fun N => (μs N).map f) (μ.map f) := by
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ h hf

/-- Random variables with prescribed laws inherit `TendstoInDistribution` from convergence of
those laws. -/
theorem tendstoInDistribution_of_convInDist {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {Ls : ℕ → ProbabilityMeasure ℝ} {L : ProbabilityMeasure ℝ}
    (hX : ∀ N, HasLaw (X N) (Ls N : Measure ℝ) P) (hZ : HasLaw Z (L : Measure ℝ) P')
    (h : ConvInDist Ls L) : TendstoInDistribution X atTop Z (fun _ => P) P' := by
  refine ⟨fun N => (hX N).aemeasurable, hZ.aemeasurable, ?_⟩
  have hmap : (fun N => (⟨P.map (X N), inferInstance⟩ : ProbabilityMeasure ℝ)) = Ls := by
    funext N
    exact Subtype.ext (hX N).map_eq
  have hmapZ : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) = L := Subtype.ext hZ.map_eq
  rw [hmap, hmapZ]
  exact h

/-- `TendstoInDistribution` implies convergence of any prescribed laws of the variables. -/
theorem convInDist_of_tendstoInDistribution {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {Ls : ℕ → ProbabilityMeasure ℝ} {L : ProbabilityMeasure ℝ}
    (hX : ∀ N, HasLaw (X N) (Ls N : Measure ℝ) P) (hZ : HasLaw Z (L : Measure ℝ) P')
    (h : TendstoInDistribution X atTop Z (fun _ => P) P') : ConvInDist Ls L := by
  have hmap : (fun N => (⟨P.map (X N), inferInstance⟩ : ProbabilityMeasure ℝ)) = Ls := by
    funext N
    exact Subtype.ext (hX N).map_eq
  have hmapZ : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) = L := Subtype.ext hZ.map_eq
  rw [← hmap, ← hmapZ]
  exact h.tendsto

/-- **Slutsky's difference theorem**, at the level of laws: if `X N` converges in distribution,
and `X N - Y N` tends to zero in probability on their common space, then `Y N` converges to the
same law. -/
theorem convInDist_of_tendstoInMeasure_sub {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    {Xs Ys : ℕ → ProbabilityMeasure ℝ} {L : ProbabilityMeasure ℝ}
    (hX : ∀ N, HasLaw (X N) (Xs N : Measure ℝ) P)
    (hY : ∀ N, HasLaw (Y N) (Ys N : Measure ℝ) P) (hZ : HasLaw Z (L : Measure ℝ) P')
    (h : ConvInDist Xs L)
    (hXY : TendstoInMeasure P (fun N ω => X N ω - Y N ω) atTop (fun _ => 0)) :
    ConvInDist Ys L := by
  have hXZ := tendstoInDistribution_of_convInDist hX hZ h
  have hYX : TendstoInMeasure P (Y - X) atTop 0 := by
    rw [tendstoInMeasure_iff_norm] at hXY ⊢
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero, ← norm_neg (X _ _ - Y _ _), neg_sub] using hXY
  have hYZ := tendstoInDistribution_of_tendstoInMeasure_sub Y Z hXZ hYX
    (fun N => (hY N).aemeasurable)
  exact convInDist_of_tendstoInDistribution hY hZ hYZ

/-- Two real probability measures with the same real CDF are equal. -/
theorem probabilityMeasure_eq_of_cdf {μ ν : ProbabilityMeasure ℝ}
    (h : ∀ x : ℝ, (μ : Measure ℝ).real (Set.Iic x) = (ν : Measure ℝ).real (Set.Iic x)) :
    μ = ν := by
  apply Subtype.ext
  apply MeasureTheory.Measure.eq_of_cdf (μ : Measure ℝ) (ν : Measure ℝ)
  ext x
  simp only [ProbabilityTheory.cdf_eq_real, h x]

end ChaseEscape.WeakWrappers
