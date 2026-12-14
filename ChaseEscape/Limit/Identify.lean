module

public import ChaseEscape.Calc.Exp
public import ChaseEscape.Calc.GammaMoments
public import ChaseEscape.Prob.WeakWrappers
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Identification of the exponential limiting laws

This module computes the laws and moments appearing in Theorems 2--4, 6 and 7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

namespace ChaseEscape.Identify

private lemma exp_prod_real_eq_integral_sections_symm
    (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
    ((expMeasure 1).prod (expMeasure 1)).real A =
      ∫ b, (expMeasure 1).real {x | (x, b) ∈ A} ∂expMeasure 1 := by
  let _ := isProbabilityMeasure_expMeasure (r := (1 : ℝ)) one_pos
  rw [← integral_indicator_one hA]
  change (∫ z, A.indicator (fun _ => (1 : ℝ)) z ∂(expMeasure 1).prod (expMeasure 1)) = _
  rw [integral_prod_symm _ ((integrable_const 1).indicator hA)]
  congr 1
  funext b
  exact integral_indicator_one (hA.preimage
    (by fun_prop : Measurable fun x : ℝ => (x, b)))

/-- The tail of the ratio of two independent unit exponential variables. -/
lemma exp_prod_real_div_tail (x : ℝ) (hx : 0 ≤ x) :
    ((expMeasure 1).prod (expMeasure 1)).real {z | x < z.1 / z.2} = 1 / (1 + x) := by
  let _ := isProbabilityMeasure_expMeasure (r := (1 : ℝ)) one_pos
  have hb : ∀ᵐ z ∂(expMeasure 1).prod (expMeasure 1), 0 < z.2 := by
    rw [Measure.ae_prod_iff_ae_ae (by measurability)]
    exact ae_of_all _ fun _ => Exp.ae_exp_pos one_pos
  have hset : {z : ℝ × ℝ | x < z.1 / z.2} =ᵐ[(expMeasure 1).prod (expMeasure 1)]
      {z | x * z.2 < z.1} := by
    filter_upwards [hb] with z hz
    exact propext (lt_div_iff₀ hz)
  rw [measureReal_congr hset]
  rw [exp_prod_real_eq_integral_sections_symm _ (by measurability)]
  change (∫ b, (expMeasure 1).real {y | x * b < y} ∂expMeasure 1) = _
  calc
    (∫ b, (expMeasure 1).real (Ioi (x * b)) ∂expMeasure 1) =
        ∫ b, exp (-x * b) ∂expMeasure 1 := by
      apply integral_congr_ae
      filter_upwards [Exp.ae_exp_pos one_pos] with b hb
      rw [Exp.expMeasure_real_Ioi one_pos (mul_nonneg hx hb.le)]
      ring_nf
    _ = 1 / (1 + x) := by
      rw [Exp.integral_exp_expMeasure one_pos (by linarith : -x < 1)]
      congr 1
      ring


private lemma integral_recovered_density (t : ℝ) (ht : 0 ≤ t) :
    (∫ x in Icc 0 t, (1 + x) ^ (-2 : ℤ)) = 1 - 1 / (1 + t) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  have h := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := t)
    (fun x : ℝ => x ^ (-2 : ℤ)) 1
  rw [integral_zpow (Or.inr ⟨by norm_num,
    notMem_uIcc_of_lt (by norm_num) (by linarith)⟩)] at h
  rw [show (fun x : ℝ => (1 + x) ^ (-2 : ℤ)) = (fun x => (x + 1) ^ (-2 : ℤ)) by
    funext x; rw [add_comm], h]
  norm_num
  ring_nf

private lemma recovered_real_Iic_of_mem (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    recoveredCriticalMeasure.real (Iic t) =
      (if t = 1 then 1 / 2 else 0) + (1 - 1 / (1 + t)) := by
  have hcont : ContinuousOn (fun x : ℝ => (1 + x) ^ (-2 : ℤ)) (Icc 0 1) := by
    simp only [zpow_neg, zpow_ofNat]
    exact (continuousOn_const.add continuousOn_id).pow 2 |>.inv₀ fun x hx => by
      have hxpos : 0 < 1 + x := by linarith [hx.1]
      exact pow_ne_zero _ (ne_of_gt hxpos)
  have hint : Integrable ((Icc (0 : ℝ) 1).indicator fun x => (1 + x) ^ (-2 : ℤ)) :=
    (hcont.integrableOn_Icc).integrable_indicator measurableSet_Icc
  let _ : IsFiniteMeasure (volume.withDensity ((Icc (0 : ℝ) 1).indicator
      fun x => ENNReal.ofReal ((1 + x) ^ (-2 : ℤ)))) := by
    rw [show ((Icc (0 : ℝ) 1).indicator fun x => ENNReal.ofReal ((1 + x) ^ (-2 : ℤ))) =
        (fun x => ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator
          (fun x => (1 + x) ^ (-2 : ℤ)) x)) by
      funext x
      by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [Set.indicator, hx]]
    exact isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral
  have hd : (volume.withDensity ((Icc (0 : ℝ) 1).indicator
      fun x => ENNReal.ofReal ((1 + x) ^ (-2 : ℤ)))).real (Iic t) = 1 - 1 / (1 + t) := by
    rw [withDensity_real_apply_eq_integral (μ := (volume : Measure ℝ))
      (f := (Icc (0 : ℝ) 1).indicator fun x => ENNReal.ofReal ((1 + x) ^ (-2 : ℤ)))
      (s := (Iic t : Set ℝ))
      (((by fun_prop : Measurable fun x : ℝ => (1 + x) ^ (-2 : ℤ)).ennreal_ofReal).indicator
        measurableSet_Icc).aemeasurable
      (ae_of_all _ fun x _ => by
        rw [Set.indicator_apply]
        split_ifs
        · exact ENNReal.ofReal_lt_top
        · exact ENNReal.zero_lt_top) (measurableSet_Iic (α := ℝ) (a := t)).nullMeasurableSet]
    have htoreal : (fun a => ((Icc (0 : ℝ) 1).indicator
        (fun x => ENNReal.ofReal ((1 + x) ^ (-2 : ℤ))) a).toReal) =
        (Icc (0 : ℝ) 1).indicator (fun x => (1 + x) ^ (-2 : ℤ)) := by
      funext x
      by_cases hx : x ∈ Icc (0 : ℝ) 1 <;>
        simp [Set.indicator, hx, sq_nonneg (1 + x)]
    rw [htoreal, setIntegral_indicator measurableSet_Icc]
    have hset : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨hxt, hx0, _⟩; exact ⟨hx0, hxt⟩
      · rintro ⟨hx0, hxt⟩; exact ⟨hxt, hx0, hxt.trans ht1⟩
    rw [hset]
    exact integral_recovered_density t ht0
  have hfin1 : ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) (Iic t) ≠ ∞ := by
    by_cases h : 1 ≤ t <;> simp [Measure.smul_apply, Set.indicator, h]
  rw [recoveredCriticalMeasure, measureReal_add_apply hfin1 (measure_ne_top _ _),
    measureReal_ennreal_smul_apply, Measure.dirac_real_apply, hd]
  by_cases ht : t = 1
  · subst t
    norm_num
  · have htlt : t < 1 := lt_of_le_of_ne ht1 ht
    simp [Set.indicator, ht, not_le_of_gt htlt]


/-- The recovered critical law is supported on `[0, 1]`. -/
lemma ae_recoveredCriticalMeasure_mem_Icc :
    ∀ᵐ x ∂recoveredCriticalMeasure, x ∈ Icc (0 : ℝ) 1 := by
  rw [recoveredCriticalMeasure, ae_add_measure_iff]
  constructor
  · exact Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Icc).2 (by norm_num)) _
  · rw [ae_withDensity_iff
      (((by fun_prop : Measurable fun x : ℝ => (1 + x) ^ (-2 : ℤ)).ennreal_ofReal).indicator
        measurableSet_Icc)]
    filter_upwards [] with x
    intro hne
    by_contra hx
    exact hne (Set.indicator_of_notMem hx _)

/-- Real CDF of the recovered critical law. -/
lemma recoveredCriticalMeasure_real_Iic (t : ℝ) :
    recoveredCriticalMeasure.real (Iic t) =
      if t < 0 then 0 else if t < 1 then t / (1 + t) else 1 := by
  by_cases ht0 : t < 0
  · have hzero : recoveredCriticalMeasure (Iic t) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_recoveredCriticalMeasure_mem_Icc] with x hx
      exact not_le_of_gt (ht0.trans_le hx.1)
    simp [measureReal_def, hzero, ht0]
  · have ht0' : 0 ≤ t := le_of_not_gt ht0
    by_cases ht1 : t < 1
    · rw [ite_eq_right ht0, ite_eq_left ht1, recovered_real_Iic_of_mem t ht0' ht1.le,
        ite_eq_right (ne_of_lt ht1)]
      have hden : 1 + t ≠ 0 := by linarith
      field_simp
      ring
    · have ht1' : 1 ≤ t := le_of_not_gt ht1
      have hset : Iic t =ᵐ[recoveredCriticalMeasure] univ := by
        filter_upwards [ae_recoveredCriticalMeasure_mem_Icc] with x hx
        simp only [mem_Iic, mem_univ]
        exact eq_true (hx.2.trans ht1')
      rw [ite_eq_right ht0, ite_eq_right ht1, measureReal_congr hset]
      have huniv : (univ : Set ℝ) =ᵐ[recoveredCriticalMeasure] Iic 1 := by
        filter_upwards [ae_recoveredCriticalMeasure_mem_Icc] with x hx
        simp [hx.2]
      rw [measureReal_congr huniv, recovered_real_Iic_of_mem 1 zero_le_one le_rfl]
      norm_num

/-- The recovered critical law has unit total mass. -/
lemma isProbabilityMeasure_recoveredCriticalMeasure :
    IsProbabilityMeasure recoveredCriticalMeasure := by
  rw [isProbabilityMeasure_iff_real]
  have huniv : (univ : Set ℝ) =ᵐ[recoveredCriticalMeasure] Iic 1 := by
    filter_upwards [ae_recoveredCriticalMeasure_mem_Icc] with x hx
    simp [hx.2]
  calc
    recoveredCriticalMeasure.real univ = recoveredCriticalMeasure.real (Iic 1) :=
      measureReal_congr huniv
    _ = 1 := by rw [recoveredCriticalMeasure_real_Iic]; norm_num

/-- The recovered critical law, packaged as a probability measure. -/
noncomputable def recoveredCriticalProbabilityMeasure : ProbabilityMeasure ℝ :=
  ⟨recoveredCriticalMeasure, isProbabilityMeasure_recoveredCriticalMeasure⟩

/-- Coercion of the packaged recovered law to a measure. -/
@[simp] lemma coe_recoveredCriticalProbabilityMeasure :
    (recoveredCriticalProbabilityMeasure : Measure ℝ) = recoveredCriticalMeasure := rfl


private lemma ae_exp_prod_min_one_div_mem_Icc :
    ∀ᵐ z ∂(expMeasure 1).prod (expMeasure 1),
      min 1 (z.1 / z.2) ∈ Icc (0 : ℝ) 1 := by
  let _ := isProbabilityMeasure_expMeasure (r := (1 : ℝ)) one_pos
  rw [Measure.ae_prod_iff_ae_ae (by measurability)]
  filter_upwards [Exp.ae_exp_pos one_pos] with x hx
  filter_upwards [Exp.ae_exp_pos one_pos] with b hb
  exact ⟨le_min zero_le_one (div_nonneg hx.le hb.le), min_le_left _ _⟩

/-- `min (1, X/B)` has the recovered critical law for independent unit exponentials. -/
lemma expOne_prod_map_min_one_div :
    ((expOne : Measure ℝ).prod expOne).map
      (fun z => min 1 (z.1 / z.2)) = recoveredCriticalMeasure := by
  let _ := isProbabilityMeasure_expMeasure (r := (1 : ℝ)) one_pos
  let _ : IsProbabilityMeasure recoveredCriticalMeasure :=
    isProbabilityMeasure_recoveredCriticalMeasure
  apply Measure.eq_of_cdf
  ext t
  simp only [cdf_eq_real, recoveredCriticalMeasure_real_Iic]
  by_cases ht0 : t < 0
  · rw [ite_eq_left ht0]
    change (((expMeasure 1).prod (expMeasure 1)).map
      (fun z => min 1 (z.1 / z.2))).real (Iic t) = 0
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iic, measureReal_def]
    have hzero : ((expMeasure 1).prod (expMeasure 1))
        ((fun z : ℝ × ℝ => min 1 (z.1 / z.2)) ⁻¹' Iic t) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_exp_prod_min_one_div_mem_Icc] with z hz
      exact not_le_of_gt (ht0.trans_le hz.1)
    rw [hzero]
    rfl
  · have ht0' : 0 ≤ t := le_of_not_gt ht0
    rw [ite_eq_right ht0]
    by_cases ht1 : t < 1
    · rw [ite_eq_left ht1]
      change (((expMeasure 1).prod (expMeasure 1)).map
        (fun z => min 1 (z.1 / z.2))).real (Iic t) = t / (1 + t)
      rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
      have hpre : (fun z : ℝ × ℝ => min 1 (z.1 / z.2)) ⁻¹' Iic t =
          {z | t < min 1 (z.1 / z.2)}ᶜ := by
        ext z
        simp only [mem_preimage, mem_Iic, mem_compl_iff, mem_ofPred_eq, not_lt]
      rw [hpre, measureReal_compl (by measurability), probReal_univ]
      have htail : {z : ℝ × ℝ | t < min 1 (z.1 / z.2)} = {z | t < z.1 / z.2} := by
        ext z
        simp only [mem_ofPred_eq, lt_min_iff]
        exact ⟨fun h => h.2, fun h => ⟨ht1, h⟩⟩
      rw [htail, exp_prod_real_div_tail t ht0']
      have hden : 1 + t ≠ 0 := by linarith
      field_simp
      ring
    · rw [ite_eq_right ht1]
      change (((expMeasure 1).prod (expMeasure 1)).map
        (fun z => min 1 (z.1 / z.2))).real (Iic t) = 1
      rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
      have hset : (fun z : ℝ × ℝ => min 1 (z.1 / z.2)) ⁻¹' Iic t =ᵐ[
          (expMeasure 1).prod (expMeasure 1)] univ := by
        filter_upwards [ae_exp_prod_min_one_div_mem_Icc] with z hz
        exact eq_true (hz.2.trans (le_of_not_gt ht1))
      rw [measureReal_congr hset, probReal_univ]

/-- The probability that the first of two independent unit exponentials exceeds the second. -/
lemma exp_prod_real_gt :
    ((expMeasure 1).prod (expMeasure 1)).real {z | z.2 < z.1} = 1 / 2 := by
  let _ := isProbabilityMeasure_expMeasure (r := (1 : ℝ)) one_pos
  have hb : ∀ᵐ z ∂(expMeasure 1).prod (expMeasure 1), 0 < z.2 := by
    rw [Measure.ae_prod_iff_ae_ae (by measurability)]
    exact ae_of_all _ fun _ => Exp.ae_exp_pos one_pos
  have hset : {z : ℝ × ℝ | z.2 < z.1} =ᵐ[(expMeasure 1).prod (expMeasure 1)]
      {z | 1 < z.1 / z.2} := by
    filter_upwards [hb] with z hz
    exact propext (one_lt_div hz).symm
  rw [measureReal_congr hset, exp_prod_real_div_tail 1 zero_le_one]
  norm_num

/-- On a general probability space, `min (1, X/B)` has the recovered critical law. -/
lemma hasLaw_min_one_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X B : Ω → ℝ}
    (hX : HasLaw X (expOne : Measure ℝ) P) (hB : HasLaw B (expOne : Measure ℝ) P)
    (hXB : IndepFun X B P) :
    HasLaw (fun ω => min 1 (X ω / B ω)) recoveredCriticalMeasure P := by
  have hp := hXB.hasLaw_prod hX hB
  have hm : AEMeasurable (fun z : ℝ × ℝ => min 1 (z.1 / z.2))
      ((expOne : Measure ℝ).prod expOne) := by fun_prop
  have h := (hasLaw_map hm).fun_comp hp
  rw [expOne_prod_map_min_one_div] at h
  exact h


private lemma integral_infected_density (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1) :
    (∫ x in Icc 0 t, (2 - x) ^ (-2 : ℤ)) = 1 / (2 - t) - 1 / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht0]
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
    (fun x : ℝ => x ^ (-2 : ℤ)) 2
  rw [integral_zpow (Or.inr ⟨by norm_num, notMem_uIcc_of_lt (by linarith) (by linarith)⟩)] at h
  rw [h]
  have h1 : (2 : ℝ) - t ≠ 0 := by linarith
  norm_num
  field_simp
  ring

private lemma infected_real_Iic_of_mem (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    infectedCriticalMeasure.real (Iic t) = 1 / (2 - t) := by
  have hcont : ContinuousOn (fun x : ℝ => (2 - x) ^ (-2 : ℤ)) (Icc 0 1) := by
    simp only [zpow_neg, zpow_ofNat]
    exact (continuousOn_const.sub continuousOn_id).pow 2 |>.inv₀ fun x hx => by
      have hxpos : 0 < 2 - x := by linarith [hx.2]
      exact pow_ne_zero _ (ne_of_gt hxpos)
  have hint : Integrable ((Icc (0 : ℝ) 1).indicator fun x => (2 - x) ^ (-2 : ℤ)) :=
    (hcont.integrableOn_Icc).integrable_indicator measurableSet_Icc
  let _ : IsFiniteMeasure (volume.withDensity ((Icc (0 : ℝ) 1).indicator
      fun x => ENNReal.ofReal ((2 - x) ^ (-2 : ℤ)))) := by
    rw [show ((Icc (0 : ℝ) 1).indicator fun x => ENNReal.ofReal ((2 - x) ^ (-2 : ℤ))) =
        (fun x => ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator
          (fun x => (2 - x) ^ (-2 : ℤ)) x)) by
      funext x
      by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [Set.indicator, hx]]
    exact isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral
  have hd : (volume.withDensity ((Icc (0 : ℝ) 1).indicator
      fun x => ENNReal.ofReal ((2 - x) ^ (-2 : ℤ)))).real (Iic t) =
      1 / (2 - t) - 1 / 2 := by
    rw [withDensity_real_apply_eq_integral (μ := (volume : Measure ℝ))
      (f := (Icc (0 : ℝ) 1).indicator fun x => ENNReal.ofReal ((2 - x) ^ (-2 : ℤ)))
      (s := (Iic t : Set ℝ))
      (((by fun_prop : Measurable fun x : ℝ => (2 - x) ^ (-2 : ℤ)).ennreal_ofReal).indicator
        measurableSet_Icc).aemeasurable
      (ae_of_all _ fun x _ => by
        rw [Set.indicator_apply]
        split_ifs
        · exact ENNReal.ofReal_lt_top
        · exact ENNReal.zero_lt_top) (measurableSet_Iic (α := ℝ) (a := t)).nullMeasurableSet]
    have htoreal : (fun a => ((Icc (0 : ℝ) 1).indicator
        (fun x => ENNReal.ofReal ((2 - x) ^ (-2 : ℤ))) a).toReal) =
        (Icc (0 : ℝ) 1).indicator (fun x => (2 - x) ^ (-2 : ℤ)) := by
      funext x
      by_cases hx : x ∈ Icc (0 : ℝ) 1 <;>
        simp [Set.indicator, hx, sq_nonneg (2 - x)]
    rw [htoreal, setIntegral_indicator measurableSet_Icc]
    have hset : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨hxt, hx0, _⟩; exact ⟨hx0, hxt⟩
      · rintro ⟨hx0, hxt⟩; exact ⟨hxt, hx0, hxt.trans ht1⟩
    rw [hset]
    exact integral_infected_density t ht0 ht1
  have hfin1 : ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) (Iic t) ≠ ∞ := by
    by_cases h : 0 ≤ t <;> simp [Measure.smul_apply, Set.indicator, h]
  rw [infectedCriticalMeasure, measureReal_add_apply hfin1 (measure_ne_top _ _),
    measureReal_ennreal_smul_apply, Measure.dirac_real_apply, hd]
  simp [Set.indicator, ht0]

/-- The infected critical law is supported on `[0, 1]`. -/
lemma ae_infectedCriticalMeasure_mem_Icc :
    ∀ᵐ x ∂infectedCriticalMeasure, x ∈ Icc (0 : ℝ) 1 := by
  rw [infectedCriticalMeasure, ae_add_measure_iff]
  constructor
  · exact Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Icc).2 (by norm_num)) _
  · rw [ae_withDensity_iff
      (((by fun_prop : Measurable fun x : ℝ => (2 - x) ^ (-2 : ℤ)).ennreal_ofReal).indicator
        measurableSet_Icc)]
    filter_upwards [] with x
    intro hne
    by_contra hx
    exact hne (Set.indicator_of_notMem hx _)

/-- Real CDF of the infected critical law. -/
lemma infectedCriticalMeasure_real_Iic (t : ℝ) :
    infectedCriticalMeasure.real (Iic t) =
      if t < 0 then 0 else if t < 1 then 1 / (2 - t) else 1 := by
  by_cases ht0 : t < 0
  · have hzero : infectedCriticalMeasure (Iic t) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_infectedCriticalMeasure_mem_Icc] with x hx
      exact not_le_of_gt (ht0.trans_le hx.1)
    simp [measureReal_def, hzero, ht0]
  · have ht0' : 0 ≤ t := le_of_not_gt ht0
    rw [ite_eq_right ht0]
    by_cases ht1 : t < 1
    · rw [ite_eq_left ht1, infected_real_Iic_of_mem t ht0' ht1.le]
    · have ht1' : 1 ≤ t := le_of_not_gt ht1
      rw [ite_eq_right ht1]
      have hset : Iic t =ᵐ[infectedCriticalMeasure] univ := by
        filter_upwards [ae_infectedCriticalMeasure_mem_Icc] with x hx
        exact eq_true (hx.2.trans ht1')
      rw [measureReal_congr hset]
      have huniv : (univ : Set ℝ) =ᵐ[infectedCriticalMeasure] Iic 1 := by
        filter_upwards [ae_infectedCriticalMeasure_mem_Icc] with x hx
        simp [hx.2]
      rw [measureReal_congr huniv, infected_real_Iic_of_mem 1 zero_le_one le_rfl]
      norm_num

/-- The infected critical law has unit total mass. -/
lemma isProbabilityMeasure_infectedCriticalMeasure :
    IsProbabilityMeasure infectedCriticalMeasure := by
  rw [isProbabilityMeasure_iff_real]
  have huniv : (univ : Set ℝ) =ᵐ[infectedCriticalMeasure] Iic 1 := by
    filter_upwards [ae_infectedCriticalMeasure_mem_Icc] with x hx
    simp [hx.2]
  calc
    infectedCriticalMeasure.real univ = infectedCriticalMeasure.real (Iic 1) :=
      measureReal_congr huniv
    _ = 1 := by rw [infectedCriticalMeasure_real_Iic]; norm_num

/-- The infected critical law, packaged as a probability measure. -/
noncomputable def infectedCriticalProbabilityMeasure : ProbabilityMeasure ℝ :=
  ⟨infectedCriticalMeasure, isProbabilityMeasure_infectedCriticalMeasure⟩

/-- Coercion of the packaged infected law to a measure. -/
@[simp] lemma coe_infectedCriticalProbabilityMeasure :
    (infectedCriticalProbabilityMeasure : Measure ℝ) = infectedCriticalMeasure := rfl


private lemma recovered_real_singleton (y : ℝ) :
    recoveredCriticalMeasure.real {y} = if y = 1 then 1 / 2 else 0 := by
  have hd : (volume.withDensity ((Icc (0 : ℝ) 1).indicator
      fun x => ENNReal.ofReal ((1 + x) ^ (-2 : ℤ)))) {y} = 0 :=
    (withDensity_absolutelyContinuous volume _) (measure_singleton y)
  have hfin1 : ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) {y} ≠ ∞ := by
    by_cases h : 1 = y <;> simp [Measure.smul_apply, Set.indicator, h]
  have hdreal : (volume.withDensity ((Icc (0 : ℝ) 1).indicator
      fun x => ENNReal.ofReal ((1 + x) ^ (-2 : ℤ)))).real {y} = 0 := by
    simp [measureReal_def]
  rw [recoveredCriticalMeasure, measureReal_add_apply hfin1 (by simp),
    measureReal_ennreal_smul_apply, Measure.dirac_real_apply, hdreal]
  by_cases h : y = 1
  · subst y
    norm_num [Set.indicator]
  · have h' : (1 : ℝ) ≠ y := Ne.symm h
    simp [Set.indicator, h, h']

/-- Reflection in `1/2` sends the recovered law to the corrected infected law. -/
lemma recoveredCriticalMeasure_map_one_sub :
    recoveredCriticalMeasure.map (fun x => 1 - x) = infectedCriticalMeasure := by
  let _ : IsProbabilityMeasure recoveredCriticalMeasure :=
    isProbabilityMeasure_recoveredCriticalMeasure
  let _ : IsProbabilityMeasure infectedCriticalMeasure :=
    isProbabilityMeasure_infectedCriticalMeasure
  apply Measure.eq_of_cdf
  ext t
  simp only [cdf_eq_real, infectedCriticalMeasure_real_Iic]
  rw [map_measureReal_apply (by fun_prop : Measurable fun x : ℝ => 1 - x) measurableSet_Iic]
  by_cases ht0 : t < 0
  · rw [ite_eq_left ht0, measureReal_def]
    have hzero : recoveredCriticalMeasure ((fun x : ℝ => 1 - x) ⁻¹' Iic t) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_recoveredCriticalMeasure_mem_Icc] with x hx
      exact not_le_of_gt (ht0.trans_le (by linarith [hx.2]))
    rw [hzero]
    rfl
  · rw [ite_eq_right ht0]
    have ht0' : 0 ≤ t := le_of_not_gt ht0
    by_cases ht1 : t < 1
    · rw [ite_eq_left ht1]
      by_cases ht : t = 0
      · subst t
        have hpre : (fun x : ℝ => 1 - x) ⁻¹' Iic 0 = Ici 1 := by
          ext x
          simp only [mem_preimage, mem_Iic, mem_Ici]
          constructor <;> intro h <;> linarith
        rw [hpre]
        norm_num
        have hset : Ici (1 : ℝ) =ᵐ[recoveredCriticalMeasure] {1} := by
          filter_upwards [ae_recoveredCriticalMeasure_mem_Icc] with x hx
          simp only [mem_Ici, mem_singleton_iff]
          exact propext ⟨fun h => le_antisymm hx.2 h, fun h => h.ge⟩
        rw [measureReal_congr hset, recovered_real_singleton]
        norm_num
      · have htpos : 0 < t := lt_of_le_of_ne ht0' (Ne.symm ht)
        have hy0 : 0 ≤ 1 - t := by linarith
        have hy1 : 1 - t < 1 := by linarith
        have hpre : (fun x : ℝ => 1 - x) ⁻¹' Iic t = Ici (1 - t) := by
          ext x
          simp only [mem_preimage, mem_Iic, mem_Ici]
          constructor <;> intro h <;> linarith
        rw [hpre, ← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
        have hane : ∀ᵐ x ∂recoveredCriticalMeasure, x ∉ ({1 - t} : Set ℝ) := by
          rw [← measure_eq_zero_iff_ae_notMem]
          have hreal := recovered_real_singleton (1 - t)
          rw [ite_eq_right (by intro h'; exact ht (by linarith)), measureReal_def] at hreal
          rcases (ENNReal.toReal_eq_zero_iff _).mp hreal with h | h
          · exact h
          · exact (measure_ne_top _ _ h).elim
        have hset : Iio (1 - t) =ᵐ[recoveredCriticalMeasure] Iic (1 - t) := by
          filter_upwards [hane] with x hx
          simp only [mem_Iio, mem_Iic]
          have hx' : x ≠ 1 - t := by simpa only [mem_singleton_iff] using hx
          exact propext ⟨fun h => h.le, fun h => lt_of_le_of_ne h hx'⟩
        rw [measureReal_congr hset, recovered_real_Iic_of_mem (1 - t) hy0 hy1.le,
          ite_eq_right (ne_of_lt hy1)]
        have hden : (2 : ℝ) - t ≠ 0 := by linarith
        field_simp [hden]
        ring
    · rw [ite_eq_right ht1]
      have hset : (fun x : ℝ => 1 - x) ⁻¹' Iic t =ᵐ[recoveredCriticalMeasure] univ := by
        filter_upwards [ae_recoveredCriticalMeasure_mem_Icc] with x hx
        exact eq_true (by
          change 1 - x ≤ t
          linarith [hx.1, le_of_not_gt ht1])
      rw [measureReal_congr hset, probReal_univ]

/-- `1 - min (1, X/B)` has the corrected infected critical law. -/
lemma one_sub_expOne_prod_map_min_one_div :
    ((expOne : Measure ℝ).prod expOne).map
      (fun z => 1 - min 1 (z.1 / z.2)) = infectedCriticalMeasure := by
  rw [show (fun z : ℝ × ℝ => 1 - min 1 (z.1 / z.2)) =
      (fun x => 1 - x) ∘ (fun z => min 1 (z.1 / z.2)) by rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), expOne_prod_map_min_one_div,
    recoveredCriticalMeasure_map_one_sub]

/-- On a general probability space, `1 - min (1, X/B)` has the infected critical law. -/
lemma hasLaw_one_sub_min_one_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X B : Ω → ℝ}
    (hX : HasLaw X (expOne : Measure ℝ) P) (hB : HasLaw B (expOne : Measure ℝ) P)
    (hXB : IndepFun X B P) :
    HasLaw (fun ω => 1 - min 1 (X ω / B ω)) infectedCriticalMeasure P := by
  have hU := hasLaw_min_one_div hX hB hXB
  have hm : AEMeasurable (fun x : ℝ => 1 - x) recoveredCriticalMeasure := by fun_prop
  have h := (hasLaw_map hm).fun_comp hU
  rw [recoveredCriticalMeasure_map_one_sub] at h
  exact h


/-- `x ↦ x^λ` transports `expOne` to `powExpLaw λ`. -/
lemma hasLaw_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (expOne : Measure ℝ) P) (lam : ℝ) :
    HasLaw (fun ω => X ω ^ lam) (powExpLaw lam : Measure ℝ) P := by
  have hm : AEMeasurable (fun x : ℝ => x ^ lam) (expOne : Measure ℝ) := by fun_prop
  exact (hasLaw_map hm).fun_comp hX

/-- The ratio `X / B^(1/λ)` transports independent exponential laws to `expOfPowExpLaw λ`. -/
lemma hasLaw_div_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X B : Ω → ℝ}
    (hX : HasLaw X (expOne : Measure ℝ) P) (hB : HasLaw B (expOne : Measure ℝ) P)
    (hXB : IndepFun X B P) (lam : ℝ) :
    HasLaw (fun ω => X ω / B ω ^ (1 / lam)) (expOfPowExpLaw lam : Measure ℝ) P := by
  have hp := hXB.hasLaw_prod hX hB
  have hm : AEMeasurable (fun z : ℝ × ℝ => z.1 / z.2 ^ (1 / lam))
      ((expOne : Measure ℝ).prod expOne) := by fun_prop
  exact (hasLaw_map hm).fun_comp hp

/-- The success probability `1/2` in Mathlib's unit-interval parameter type. -/
noncomputable def criticalGeometricParameter : unitInterval :=
  ⟨1 / 2, by norm_num⟩

/-- The geometric law `P(G=j) = 2^(-(j+1))` on `ℕ`. -/
noncomputable def criticalGeometricMeasure : ProbabilityMeasure ℕ :=
  ⟨geometricMeasure criticalGeometricParameter, inferInstance⟩

/-- Exact point masses of the critical geometric measure. -/
lemma criticalGeometricMeasure_real_singleton (j : ℕ) :
    (criticalGeometricMeasure : Measure ℕ).real {j} = 1 / 2 ^ (j + 1) := by
  change (geometricMeasure criticalGeometricParameter).real {j} = _
  rw [geometricMeasure_real_singleton (by
    intro h
    have hv := congrArg Subtype.val h
    norm_num [criticalGeometricParameter] at hv)]
  change (1 - (1 / 2 : ℝ)) ^ j * (1 / 2) = _
  norm_num [div_eq_mul_inv, pow_succ]
  field_simp
  rw [← mul_pow]
  norm_num

private lemma memLp_recovered_id (p : ℝ≥0∞) : MemLp id p recoveredCriticalMeasure := by
  let _ : IsProbabilityMeasure recoveredCriticalMeasure :=
    isProbabilityMeasure_recoveredCriticalMeasure
  exact memLp_of_bounded ae_recoveredCriticalMeasure_mem_Icc (by fun_prop) p

private lemma memLp_infected_id (p : ℝ≥0∞) : MemLp id p infectedCriticalMeasure := by
  let _ : IsProbabilityMeasure infectedCriticalMeasure :=
    isProbabilityMeasure_infectedCriticalMeasure
  exact memLp_of_bounded ae_infectedCriticalMeasure_mem_Icc (by fun_prop) p

/-- Every nonnegative real-power moment of the recovered law is finite. -/
lemma integrable_recoveredCriticalMeasure_rpow {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x => |x| ^ p) recoveredCriticalMeasure := by
  let _ : IsProbabilityMeasure recoveredCriticalMeasure := isProbabilityMeasure_recoveredCriticalMeasure
  refine Integrable.mono' (integrable_const 1) (by fun_prop) ?_
  filter_upwards [ae_recoveredCriticalMeasure_mem_Icc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  calc
    |x| ^ p ≤ 1 ^ p := Real.rpow_le_rpow (abs_nonneg x) (by simpa [abs_of_nonneg hx.1] using hx.2) hp
    _ = 1 := Real.one_rpow p

/-- Every nonnegative real-power moment of the infected law is finite. -/
lemma integrable_infectedCriticalMeasure_rpow {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x => |x| ^ p) infectedCriticalMeasure := by
  let _ : IsProbabilityMeasure infectedCriticalMeasure := isProbabilityMeasure_infectedCriticalMeasure
  refine Integrable.mono' (integrable_const 1) (by fun_prop) ?_
  filter_upwards [ae_infectedCriticalMeasure_mem_Icc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  calc
    |x| ^ p ≤ 1 ^ p := Real.rpow_le_rpow (abs_nonneg x) (by simpa [abs_of_nonneg hx.1] using hx.2) hp
    _ = 1 := Real.one_rpow p

private lemma integral_recovered_moment_one :
    (∫ x in Icc (0 : ℝ) 1, x * (1 + x) ^ (-2 : ℤ)) = Real.log 2 - 1 / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := (fun x => Real.log (1 + x)) + (fun x => (1 + x)⁻¹)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (x * (1 + x) ^ (-2 : ℤ)) x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hne : 1 + x ≠ 0 := by linarith [hx.1]
    have hf : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    have h := (hf.log hne).add (hf.inv hne)
    have heq : 1 / (1 + x) + -1 / (1 + x) ^ 2 = x * (1 + x) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_ofNat]
      field_simp
      ring
    rw [heq] at h
    exact h
  have hcont : ContinuousOn (fun x : ℝ => x * (1 + x) ^ (-2 : ℤ)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    simp only [zpow_neg, zpow_ofNat]
    exact continuousOn_id.mul ((continuousOn_const.add continuousOn_id).pow 2 |>.inv₀
      fun x hx => by
        have hne : 1 + x ≠ 0 := by linarith [hx.1]
        exact pow_ne_zero _ hne)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  norm_num [F]
  ring

private lemma integral_infected_moment_one :
    (∫ x in Icc (0 : ℝ) 1, x * (2 - x) ^ (-2 : ℤ)) = 1 - Real.log 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := fun x => Real.log (2 - x) + 2 / (2 - x)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (x * (2 - x) ^ (-2 : ℤ)) x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hne : 2 - x ≠ 0 := by linarith [hx.2]
    have hf : HasDerivAt (fun y : ℝ => 2 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 2
    have h := (hf.log hne).add ((hf.inv hne).const_mul 2)
    have heq : -1 / (2 - x) + 2 * (-(-1) / (2 - x) ^ 2) = x * (2 - x) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_ofNat]
      field_simp
      ring
    rw [heq] at h
    change HasDerivAt ((fun y : ℝ => Real.log (2 - y)) + (fun y => 2 * (2 - y)⁻¹))
      (x * (2 - x) ^ (-2 : ℤ)) x
    exact h
  have hcont : ContinuousOn (fun x : ℝ => x * (2 - x) ^ (-2 : ℤ)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    simp only [zpow_neg, zpow_ofNat]
    exact continuousOn_id.mul ((continuousOn_const.sub continuousOn_id).pow 2 |>.inv₀
      fun x hx => by
        have hne : 2 - x ≠ 0 := by linarith [hx.2]
        exact pow_ne_zero _ hne)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  norm_num [F]
  ring


/-- The mean of the recovered critical law is `log 2`. -/
lemma integral_recoveredCriticalMeasure_id :
    (∫ x, x ∂recoveredCriticalMeasure) = Real.log 2 := by
  let f : ℝ → ℝ := fun x => (1 + x) ^ (-2 : ℤ)
  let g : ℝ → ℝ := fun x => x * f x
  let den : Measure ℝ := volume.withDensity ((Icc (0 : ℝ) 1).indicator
    fun x => ENNReal.ofReal (f x))
  have hf : Measurable f := by fun_prop
  have hfenn : Measurable ((Icc (0 : ℝ) 1).indicator fun x => ENNReal.ofReal (f x)) :=
    (hf.ennreal_ofReal).indicator measurableSet_Icc
  have htop : ∀ᵐ x ∂(volume : Measure ℝ),
      ((Icc (0 : ℝ) 1).indicator fun x => ENNReal.ofReal (f x)) x < ∞ := by
    filter_upwards [] with x
    rw [Set.indicator_apply]
    split_ifs
    · exact ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
  have hfun : (fun x => id x * (((Icc (0 : ℝ) 1).indicator
      fun x => ENNReal.ofReal (f x)) x).toReal) = (Icc (0 : ℝ) 1).indicator g := by
    funext x
    have hfx : 0 ≤ f x := by
      dsimp [f]
      rw [zpow_neg, zpow_ofNat]
      exact inv_nonneg.mpr (sq_nonneg _)
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;>
      simp [Set.indicator, hx, g, hfx]
  have hcontg : ContinuousOn g (Icc (0 : ℝ) 1) := by
    exact continuousOn_id.mul (by
      simp only [f, zpow_neg, zpow_ofNat]
      exact (continuousOn_const.add continuousOn_id).pow 2 |>.inv₀ fun x hx => by
        have hne : 1 + x ≠ 0 := by linarith [hx.1]
        exact pow_ne_zero _ hne)
  have hden : Integrable id den := by
    change Integrable id (volume.withDensity ((Icc (0 : ℝ) 1).indicator
      fun x => ENNReal.ofReal (f x)))
    rw [integrable_withDensity_iff hfenn htop]
    change Integrable (fun x => id x * (((Icc (0 : ℝ) 1).indicator
      fun x => ENNReal.ofReal (f x)) x).toReal)
    rw [hfun]
    exact (hcontg.integrableOn_Icc).integrable_indicator measurableSet_Icc
  change (∫ x, id x ∂((1 / 2 : ℝ≥0∞) • Measure.dirac 1 + den)) = _
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure _) hden,
    integral_smul_measure, integral_dirac]
  change (1 / 2 : ℝ≥0∞).toReal • (1 : ℝ) + (∫ x, x ∂den) = _
  change (1 / 2 : ℝ≥0∞).toReal • (1 : ℝ) +
    (∫ x, id x ∂volume.withDensity ((Icc (0 : ℝ) 1).indicator
      fun x => ENNReal.ofReal (f x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hfenn htop id]
  rw [show (fun x => (((Icc (0 : ℝ) 1).indicator fun x => ENNReal.ofReal (f x)) x).toReal •
      id x) = (Icc (0 : ℝ) 1).indicator g by
    funext x
    have hfx : 0 ≤ f x := by
      dsimp [f]
      rw [zpow_neg, zpow_ofNat]
      exact inv_nonneg.mpr (sq_nonneg _)
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;>
      simp [Set.indicator, hx, g, hfx] ; ring]
  rw [integral_indicator measurableSet_Icc]
  change (1 / 2 : ℝ≥0∞).toReal • (1 : ℝ) + (∫ x in Icc (0 : ℝ) 1, g x) = _
  rw [show (fun x => g x) = (fun x => x * (1 + x) ^ (-2 : ℤ)) by rfl,
    integral_recovered_moment_one]
  norm_num
  exact ENNReal.div_ne_top (by norm_num) (by norm_num)

/-- The mean of the infected critical law is `1 - log 2`. -/
lemma integral_infectedCriticalMeasure_id :
    (∫ x, x ∂infectedCriticalMeasure) = 1 - Real.log 2 := by
  let f : ℝ → ℝ := fun x => (2 - x) ^ (-2 : ℤ)
  let g : ℝ → ℝ := fun x => x * f x
  let den : Measure ℝ := volume.withDensity ((Icc (0 : ℝ) 1).indicator
    fun x => ENNReal.ofReal (f x))
  have hf : Measurable f := by fun_prop
  have hfenn : Measurable ((Icc (0 : ℝ) 1).indicator fun x => ENNReal.ofReal (f x)) :=
    (hf.ennreal_ofReal).indicator measurableSet_Icc
  have htop : ∀ᵐ x ∂(volume : Measure ℝ),
      ((Icc (0 : ℝ) 1).indicator fun x => ENNReal.ofReal (f x)) x < ∞ := by
    filter_upwards [] with x
    rw [Set.indicator_apply]
    split_ifs
    · exact ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
  have hfun : (fun x => id x * (((Icc (0 : ℝ) 1).indicator
      fun x => ENNReal.ofReal (f x)) x).toReal) = (Icc (0 : ℝ) 1).indicator g := by
    funext x
    have hfx : 0 ≤ f x := by
      dsimp [f]
      rw [zpow_neg, zpow_ofNat]
      exact inv_nonneg.mpr (sq_nonneg _)
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;>
      simp [Set.indicator, hx, g, hfx]
  have hcontg : ContinuousOn g (Icc (0 : ℝ) 1) := by
    exact continuousOn_id.mul (by
      simp only [f, zpow_neg, zpow_ofNat]
      exact (continuousOn_const.sub continuousOn_id).pow 2 |>.inv₀ fun x hx => by
        have hne : 2 - x ≠ 0 := by linarith [hx.2]
        exact pow_ne_zero _ hne)
  have hden : Integrable id den := by
    change Integrable id (volume.withDensity ((Icc (0 : ℝ) 1).indicator
      fun x => ENNReal.ofReal (f x)))
    rw [integrable_withDensity_iff hfenn htop]
    change Integrable (fun x => id x * (((Icc (0 : ℝ) 1).indicator
      fun x => ENNReal.ofReal (f x)) x).toReal)
    rw [hfun]
    exact (hcontg.integrableOn_Icc).integrable_indicator measurableSet_Icc
  change (∫ x, id x ∂((1 / 2 : ℝ≥0∞) • Measure.dirac 0 + den)) = _
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure _) hden,
    integral_smul_measure, integral_dirac]
  change (1 / 2 : ℝ≥0∞).toReal • (0 : ℝ) + (∫ x, x ∂den) = _
  change (1 / 2 : ℝ≥0∞).toReal • (0 : ℝ) +
    (∫ x, id x ∂volume.withDensity ((Icc (0 : ℝ) 1).indicator
      fun x => ENNReal.ofReal (f x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hfenn htop id]
  rw [show (fun x => (((Icc (0 : ℝ) 1).indicator fun x => ENNReal.ofReal (f x)) x).toReal •
      id x) = (Icc (0 : ℝ) 1).indicator g by
    funext x
    have hfx : 0 ≤ f x := by
      dsimp [f]
      rw [zpow_neg, zpow_ofNat]
      exact inv_nonneg.mpr (sq_nonneg _)
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;>
      simp [Set.indicator, hx, g, hfx] ; ring]
  rw [integral_indicator measurableSet_Icc]
  change (1 / 2 : ℝ≥0∞).toReal • (0 : ℝ) + (∫ x in Icc (0 : ℝ) 1, g x) = _
  rw [show (fun x => g x) = (fun x => x * (2 - x) ^ (-2 : ℤ)) by rfl,
    integral_infected_moment_one]
  norm_num
  exact ENNReal.div_ne_top (by norm_num) (by norm_num)

end ChaseEscape.Identify
