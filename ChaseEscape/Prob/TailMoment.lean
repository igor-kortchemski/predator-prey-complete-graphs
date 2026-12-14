module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Polynomial tails give uniformly bounded moments

The explicit bound is obtained from the power-layer-cake formula.  On `(0,1]` the tail is
bounded by one, and on `(1,∞)` it is bounded by the assumed polynomial tail.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ChaseEscape.TailMoment

/-- The constant produced by the layer-cake proof for a `K * x^(-v)` tail bound and a moment of
order `r < v`. -/
noncomputable def momentConstant (K v r : ℝ) : ℝ := 1 + K * r / (v - r)

private lemma integrable_initial (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (r - 1)) (Set.Ioc 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact intervalIntegral.intervalIntegrable_rpow' (by linarith)

private lemma integral_initial (r : ℝ) (hr : 0 < r) :
    ∫ t in Set.Ioc 0 1, t ^ (r - 1) = 1 / r := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : -1 < r - 1))]
  simp [Real.zero_rpow hr.ne']

private lemma integral_tail (K v r : ℝ) (_hr : 0 < r) (hrv : r < v) :
    IntegrableOn (fun t : ℝ => K * t ^ (r - v - 1)) (Set.Ioi 1) ∧
      ∫ t in Set.Ioi 1, K * t ^ (r - v - 1) = K / (v - r) := by
  have hvi : IntegrableOn (fun t : ℝ => t ^ (r - v - 1)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine ⟨hvi.const_mul K, ?_⟩
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
  simp only [Real.one_rpow]
  have hrv0 : r - v ≠ 0 := sub_ne_zero.mpr hrv.ne
  have hvr0 : v - r ≠ 0 := sub_ne_zero.mpr hrv.ne'
  field_simp [show r - v - 1 + 1 = r - v by ring, hrv0, hvr0]
  ring

private lemma tail_weight_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T : Ω → ℝ} {K v r t : ℝ} (ht : 0 < t) (htail : ∀ x : ℝ, 1 ≤ x → μ.real {a | x < T a} ≤ K * x ^ (-v))
    (g : ℝ → ℝ)
    (hg : g = (Set.Ioc 0 1).indicator (fun t : ℝ => t ^ (r - 1)) +
      (Set.Ioi 1).indicator (fun t : ℝ => K * t ^ (r - v - 1))) :
    μ {a | t < T a} * ENNReal.ofReal (t ^ (r - 1)) ≤ ENNReal.ofReal (g t) := by
  by_cases ht1 : t ≤ 1
  · have htmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht, ht1⟩
    have hntmem : t ∉ Set.Ioi (1 : ℝ) := by exact not_lt.mpr ht1
    rw [hg]
    simp only [Pi.add_apply, Set.indicator_of_mem htmem, Set.indicator_of_notMem hntmem,
      add_zero]
    rw [← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    simpa using mul_le_mul_of_nonneg_right (measureReal_le_one (μ := μ))
      (Real.rpow_nonneg ht.le (r - 1))
  · have ht1' : 1 ≤ t := (lt_of_not_ge ht1).le
    have htmem : t ∈ Set.Ioi (1 : ℝ) := lt_of_not_ge ht1
    have hntmem : t ∉ Set.Ioc (0 : ℝ) 1 := by exact fun hmem => (not_le_of_gt htmem) hmem.2
    rw [hg]
    simp only [Pi.add_apply, Set.indicator_of_mem htmem, Set.indicator_of_notMem hntmem,
      zero_add]
    rw [← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    calc
      μ.real {a | t < T a} * t ^ (r - 1) ≤ (K * t ^ (-v)) * t ^ (r - 1) :=
        mul_le_mul_of_nonneg_right (htail t ht1') (Real.rpow_nonneg ht.le (r - 1))
      _ = K * t ^ (r - v - 1) := by
        rw [mul_assoc, ← Real.rpow_add ht]
        congr 2
        ring

/-- If a nonnegative variable has a polynomial tail bound `P(T > x) ≤ K*x^(-v)` for `x ≥ 1`,
then its `r`-th moment is finite and is at most `1 + K*r/(v-r)` whenever `0 < r < v`. -/
theorem integrable_and_integral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T : Ω → ℝ} (hT : AEMeasurable T μ) (hT0 : 0 ≤ᵐ[μ] T)
    {K v r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) (hrv : r < v)
    (htail : ∀ x : ℝ, 1 ≤ x → μ.real {a | x < T a} ≤ K * x ^ (-v)) :
    Integrable (fun a => T a ^ r) μ ∧ ∫ a, T a ^ r ∂μ ≤ momentConstant K v r := by
  let g : ℝ → ℝ := (Set.Ioc 0 1).indicator (fun t : ℝ => t ^ (r - 1)) +
    (Set.Ioi 1).indicator (fun t : ℝ => K * t ^ (r - v - 1))
  have hg_eq : g = (Set.Ioc 0 1).indicator (fun t : ℝ => t ^ (r - 1)) +
      (Set.Ioi 1).indicator (fun t : ℝ => K * t ^ (r - v - 1)) := rfl
  have hg1 : IntegrableOn g (Set.Ioc 0 1) := by
    apply (integrable_initial r hr).congr_fun _ measurableSet_Ioc
    intro t ht
    simp [g, Set.indicator_of_mem ht, Set.indicator_of_notMem (show t ∉ Set.Ioi (1 : ℝ) by
      exact fun hmem => (not_le_of_gt hmem) ht.2)]
  have hg2 : IntegrableOn g (Set.Ioi 1) := by
    apply (integral_tail K v r hr hrv).1.congr_fun _ measurableSet_Ioi
    intro t ht
    simp [g, Set.indicator_of_mem ht, Set.indicator_of_notMem (show t ∉ Set.Ioc (0 : ℝ) 1 by
      exact fun hmem => (not_le_of_gt ht) hmem.2)]
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
    exact ⟨hg1, hg2⟩
  have hg0 : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 0)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases ht1 : t ≤ 1
    · simp [g, Set.indicator_of_mem (show t ∈ Set.Ioc (0 : ℝ) 1 from ⟨ht, ht1⟩),
        Set.indicator_of_notMem (show t ∉ Set.Ioi (1 : ℝ) from
          fun hmem => (not_le_of_gt hmem) ht1),
        Real.rpow_nonneg ht.le]
    · have ht1' : t ∈ Set.Ioi (1 : ℝ) := lt_of_not_ge ht1
      have hntmem : t ∉ Set.Ioc (0 : ℝ) 1 := fun hmem => (not_le_of_gt ht1') hmem.2
      simp only [g, Pi.add_apply, Set.indicator_of_mem ht1', Set.indicator_of_notMem hntmem,
        zero_add]
      exact mul_nonneg hK (Real.rpow_nonneg (zero_le_one.trans ht1'.le) _)
  have hweight : ∫⁻ t in Set.Ioi 0, μ {a | t < T a} * ENNReal.ofReal (t ^ (r - 1)) ≤
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (g t) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact tail_weight_le μ ht htail g hg_eq
  have hbound : ∫⁻ a, ENNReal.ofReal (T a ^ r) ∂μ ≤ ENNReal.ofReal (momentConstant K v r) := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ hT0 hT hr]
    calc
      ENNReal.ofReal r * ∫⁻ t in Set.Ioi 0,
          μ {a | t < T a} * ENNReal.ofReal (t ^ (r - 1)) ≤
          ENNReal.ofReal r * ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (g t) :=
        mul_le_mul' le_rfl hweight
      _ = ENNReal.ofReal r * ENNReal.ofReal (∫ t in Set.Ioi 0, g t) := by
        rw [ofReal_integral_eq_lintegral_ofReal hg_int hg0]
      _ = ENNReal.ofReal (r * (1 / r + K / (v - r))) := by
        have hg_integral : ∫ t in Set.Ioi 0, g t = 1 / r + K / (v - r) := by
          rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
            setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hg1 hg2]
          congr 1
          · trans ∫ t in Set.Ioc 0 1, t ^ (r - 1)
            · apply setIntegral_congr_fun measurableSet_Ioc
              intro t ht
              simp [g, Set.indicator_of_mem ht,
                Set.indicator_of_notMem (show t ∉ Set.Ioi (1 : ℝ) from not_lt.mpr ht.2)]
            · exact integral_initial r hr
          · trans ∫ t in Set.Ioi 1, K * t ^ (r - v - 1)
            · apply setIntegral_congr_fun measurableSet_Ioi
              intro t ht
              simp [g, Set.indicator_of_mem ht,
                Set.indicator_of_notMem (show t ∉ Set.Ioc (0 : ℝ) 1 from
                  fun hmem => (not_le_of_gt ht) hmem.2)]
            · exact (integral_tail K v r hr hrv).2
        rw [hg_integral, ENNReal.ofReal_mul hr.le]
      _ = ENNReal.ofReal (momentConstant K v r) := by
        congr 1
        unfold momentConstant
        field_simp
  have hpow0 : 0 ≤ᵐ[μ] fun a => T a ^ r := hT0.mono fun a ha => Real.rpow_nonneg ha r
  have hfi : HasFiniteIntegral (fun a => T a ^ r) μ :=
    (hasFiniteIntegral_iff_ofReal hpow0).2 (hbound.trans_lt ENNReal.ofReal_lt_top)
  have hint : Integrable (fun a => T a ^ r) μ :=
    ⟨(hT.pow aemeasurable_const).aestronglyMeasurable, hfi⟩
  refine ⟨hint, ?_⟩
  have hC : 0 ≤ momentConstant K v r := by
    unfold momentConstant
    have : 0 < v - r := sub_pos.mpr hrv
    positivity
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  rw [ofReal_integral_eq_lintegral_ofReal hint hpow0]
  exact hbound

/-- Uniform polynomial tails for a family of probability laws on `ℝ` give the explicit moment
bound `1 + K*r/(v-r)` for every member of the family. -/
theorem integrable_abs_rpow_and_integral_le {ι : Type*} (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {K v r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) (hrv : r < v)
    (hnonneg : ∀ i, 0 ≤ᵐ[μ i] (fun x : ℝ => x))
    (htail : ∀ i (x : ℝ), 1 ≤ x → (μ i).real {y | x < y} ≤ K * x ^ (-v)) :
    ∀ i, Integrable (fun x : ℝ => |x| ^ r) (μ i) ∧
      ∫ x, |x| ^ r ∂(μ i) ≤ momentConstant K v r := by
  intro i
  have habs : (fun x : ℝ => |x|) =ᵐ[μ i] fun x => x := hnonneg i |>.mono fun x hx => abs_of_nonneg hx
  have h := integrable_and_integral_le (μ i) aemeasurable_id (hnonneg i) hK hr hrv (htail i)
  have habsr : (fun x : ℝ => |x| ^ r) =ᵐ[μ i] fun x : ℝ => x ^ r :=
    habs.mono fun x hx => by
      change |x| ^ r = x ^ r
      change |x| = x at hx
      rw [hx]
  refine ⟨(integrable_congr habsr).2 (by simpa only [id_eq] using h.1), ?_⟩
  rw [integral_congr_ae habsr]
  simpa only [id_eq] using h.2

end ChaseEscape.TailMoment
