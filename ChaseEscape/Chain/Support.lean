module

public import ChaseEscape.Chain.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Finite support and integrability for the final jump-chain law

Every terminal state has coordinates bounded by `N + 1`. Consequently every observable is
integrable and belongs to every `L^q` space, and every expectation reduces to an explicit finite
sum.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ChaseEscape.Chain

/-- An explicit finite set containing every possible terminal state. -/
def finalSupport (N : ℕ) : Finset State :=
  Finset.range (N + 1) ×ˢ (Finset.range (N + 2) ×ˢ Finset.range (N + 2))

/-- The support of `final lam N` is contained in `finalSupport N`. -/
theorem final_support_subset {lam : ℝ} {N : ℕ} :
    (final lam N).support ⊆ (finalSupport N : Set State) := by
  intro x hx
  have hS := final_S_le hx
  have hI := final_I_le hx
  have hR := final_R_le hx
  simp only [S, I, R] at hS hI hR
  simp only [finalSupport, Finset.mem_product, Finset.mem_range, Finset.mem_coe]
  omega

/-- The support of `final lam N` is finite. -/
theorem final_support_finite {lam : ℝ} {N : ℕ} : (final lam N).support.Finite :=
  (finalSupport N).finite_toSet.subset final_support_subset

/-- Every real function is in every `L^q` space for a PMF supported in a finite set of states. -/
theorem memLp_of_support_subset {p : PMF State} {t : Finset State}
    (h : p.support ⊆ (t : Set State)) (f : State → ℝ) (q : ℝ≥0∞) : MemLp f q p.toMeasure := by
  apply MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ x ∈ t, ‖f x‖)
  have ht : (t : Set State) ∈ ae p.toMeasure := by
    rw [mem_ae_iff_prob_eq_one MeasurableSet.of_discrete,
      p.toMeasure_apply_eq_one_iff MeasurableSet.of_discrete]
    exact h
  filter_upwards [ht] with x hx
  exact Finset.single_le_sum (fun i _ => norm_nonneg (f i)) hx

/-- Every real observable is in every `L^q` space for `finalLaw`. -/
theorem final_memLp {lam : ℝ} {N : ℕ} (f : State → ℝ) (q : ℝ≥0∞) :
    MemLp f q (finalLaw lam N : Measure State) :=
  memLp_of_support_subset final_support_subset f q

/-- Every real observable is integrable for `finalLaw`. -/
theorem final_integrable {lam : ℝ} {N : ℕ} (f : State → ℝ) :
    Integrable f (finalLaw lam N : Measure State) := by
  rw [← memLp_one_iff_integrable]
  exact final_memLp f 1

/-- Expectation against `finalLaw` is the finite sum over `finalSupport`. -/
theorem expect_eq_sum {lam : ℝ} {N : ℕ} (f : State → ℝ) :
    expect lam N f = ∑ x ∈ finalSupport N, ((final lam N) x).toReal * f x := by
  unfold expect finalLaw
  change (∫ x, f x ∂(final lam N).toMeasure) = _
  rw [PMF.integral_eq_tsum _ _ (final_integrable f)]
  simp_rw [smul_eq_mul]
  apply tsum_eq_sum
  intro x hx
  have hx0 : (final lam N) x = 0 := by
    by_contra hx0
    have hxs : x ∈ (final lam N).support := hx0
    exact hx (final_support_subset hxs)
  simp [hx0]

/-- Under `lawOf`, every measurable real observable of the image is in every `L^q` space whenever
its composition with the state observable is given; finite support discharges all boundedness
requirements automatically. -/
theorem lawOf_memLp {lam : ℝ} {N : ℕ} (f : State → ℝ) (g : ℝ → ℝ) (q : ℝ≥0∞)
    (hg : AEStronglyMeasurable g (lawOf lam N f : Measure ℝ)) :
    MemLp g q (lawOf lam N f : Measure ℝ) := by
  change MemLp g q ((finalLaw lam N : Measure State).map f)
  rw [memLp_map_measure_iff hg Measurable.of_discrete.aemeasurable]
  exact final_memLp (g ∘ f) q

/-- The identity is in every `L^q` space under every law `lawOf lam N f`. -/
theorem lawOf_id_memLp {lam : ℝ} {N : ℕ} (f : State → ℝ) (q : ℝ≥0∞) :
    MemLp id q (lawOf lam N f : Measure ℝ) := by
  simpa only [id_eq] using lawOf_memLp f id q stronglyMeasurable_id.aestronglyMeasurable

/-- Every almost-everywhere strongly measurable real function is integrable under `lawOf`. -/
theorem lawOf_integrable {lam : ℝ} {N : ℕ} (f : State → ℝ) (g : ℝ → ℝ)
    (hg : AEStronglyMeasurable g (lawOf lam N f : Measure ℝ)) :
    Integrable g (lawOf lam N f : Measure ℝ) := by
  change Integrable g ((finalLaw lam N : Measure State).map f)
  rw [integrable_map_measure hg Measurable.of_discrete.aemeasurable]
  exact final_integrable (g ∘ f)

/-- The real-power absolute moments occurring in `ConvInLp` are integrable under every `lawOf`. -/
theorem lawOf_abs_rpow_integrable {lam : ℝ} {N : ℕ} (f : State → ℝ) (p : ℝ) :
    Integrable (fun x : ℝ => |x| ^ p) (lawOf lam N f : Measure ℝ) := by
  apply lawOf_integrable
  have hm : Measurable (fun x : ℝ => |x| ^ p) := by
    simp_rw [Real.rpow_def_of_nonneg (abs_nonneg _) p]
    apply Measurable.ite
      (by simpa only [abs_eq_zero] using (measurableSet_eq (a := (0 : ℝ))))
      (by fun_prop) (by fun_prop)
  exact hm.aemeasurable.aestronglyMeasurable

/-- The real-power absolute moments belong to every `L^q` space under every `lawOf`. -/
theorem lawOf_abs_rpow_memLp {lam : ℝ} {N : ℕ} (f : State → ℝ) (p : ℝ) (q : ℝ≥0∞) :
    MemLp (fun x : ℝ => |x| ^ p) q (lawOf lam N f : Measure ℝ) := by
  apply lawOf_memLp
  have hm : Measurable (fun x : ℝ => |x| ^ p) := by
    simp_rw [Real.rpow_def_of_nonneg (abs_nonneg _) p]
    apply Measurable.ite
      (by simpa only [abs_eq_zero] using (measurableSet_eq (a := (0 : ℝ))))
      (by fun_prop) (by fun_prop)
  exact hm.aemeasurable.aestronglyMeasurable

end ChaseEscape.Chain
