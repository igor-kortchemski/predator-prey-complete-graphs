module

public import ChaseEscape.Defs
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Calculus for exponential laws

Density, tail, moment and race formulas for Mathlib's rate-parametrised exponential law.
-/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace ChaseEscape.Exp

/-- Integration against an exponential law, expressed using its Lebesgue density. -/
lemma integral_expMeasure {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    (∫ x, f x ∂expMeasure c) = ∫ x, exponentialPDFReal c x * f x := by
  change (∫ x, f x ∂volume.withDensity
    (fun x => ENNReal.ofReal (exponentialPDFReal c x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_exponentialPDFReal c).ennreal_ofReal]
  · congr 1
    funext x
    simp [ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hc x), smul_eq_mul]
  · exact .of_forall fun _ => ENNReal.ofReal_lt_top

/-- Integrability against an exponential law, expressed using its Lebesgue density. -/
lemma integrable_expMeasure_iff {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    Integrable f (expMeasure c) ↔ Integrable (fun x => f x * exponentialPDFReal c x) := by
  change Integrable f (volume.withDensity
    (fun x => ENNReal.ofReal (exponentialPDFReal c x))) ↔ _
  rw [integrable_withDensity_iff (measurable_exponentialPDFReal c).ennreal_ofReal]
  · simp_rw [ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hc _)]
  · exact .of_forall fun _ => ENNReal.ofReal_lt_top

/-- An exponential law has no atoms. -/
lemma expMeasure_singleton (c x : ℝ) : expMeasure c {x} = 0 := by
  exact (withDensity_absolutelyContinuous volume (exponentialPDF c)) (measure_singleton x)

/-- The upper tail of an exponential law. -/
lemma expMeasure_real_Ioi {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    (expMeasure c).real (Ioi t) = exp (-c * t) := by
  let _ := isProbabilityMeasure_expMeasure hc
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
    ← cdf_eq_real, cdf_expMeasure_eq hc, ite_eq_left ht]
  simp [neg_mul]

private lemma integrableOn_pow_mul_exp {c s : ℝ} (hc : 0 < c) (hs : -1 < s) :
    IntegrableOn (fun x : ℝ => c * (x ^ s * exp (-(c * x)))) (Ioi 0) := by
  have hpos : 0 < s + 1 := by linarith
  have h := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ => exp (-x) * x ^ (s + 1 - 1)) 0 hc).2 (by
      simpa using Real.GammaIntegral_convergent hpos)
  refine IntegrableOn.congr_fun (h.const_mul (c / c ^ s)) (fun x hx => ?_) measurableSet_Ioi
  rw [Real.mul_rpow hc.le hx.le]
  simp only [add_sub_cancel_right]
  field_simp

private lemma density_rpow_eq_indicator {c s : ℝ} :
    (fun x => |x| ^ s * exponentialPDFReal c x) =
      (Ici 0).indicator (fun x : ℝ => c * (x ^ s * exp (-(c * x)))) := by
  funext x
  by_cases hx : 0 ≤ x
  · simp [exponentialPDFReal, gammaPDFReal, hx, abs_of_nonneg hx, mul_left_comm]
  · simp [exponentialPDFReal, gammaPDFReal, hx]

/-- Absolute real-power moments of every order greater than `-1` are integrable. -/
lemma integrable_exp_rpow {c s : ℝ} (hc : 0 < c) (hs : -1 < s) :
    Integrable (fun x => |x| ^ s) (expMeasure c) := by
  rw [integrable_expMeasure_iff hc, density_rpow_eq_indicator,
    integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_pow_mul_exp hc hs

/-- Formula for an absolute real-power moment of an exponential law. -/
lemma integral_exp_rpow {c s : ℝ} (hc : 0 < c) (hs : -1 < s) :
    (∫ x, |x| ^ s ∂expMeasure c) =
      c * ((1 / c) ^ (s + 1) * Gamma (s + 1)) := by
  rw [integral_expMeasure hc]
  rw [show (fun x => exponentialPDFReal c x * |x| ^ s) =
      (Ici 0).indicator (fun x : ℝ => c * (x ^ s * exp (-(c * x)))) by
    simpa only [mul_comm] using (density_rpow_eq_indicator (c := c) (s := s))]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul]
  have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s + 1) (r := c) (by linarith) hc
  simp only [add_sub_cancel_right] at hg
  rw [hg]

private lemma density_exp_eq_indicator {c θ : ℝ} :
    (fun x => exp (θ * x) * exponentialPDFReal c x) =
      (Ici 0).indicator (fun x : ℝ => c * exp ((θ - c) * x)) := by
  funext x
  by_cases hx : 0 ≤ x
  · simp only [exponentialPDFReal, gammaPDFReal, hx, ite_true, rpow_one, Gamma_one,
      div_one, sub_self, rpow_zero, mul_one]
    rw [Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx)]
    rw [mul_comm (exp (θ * x)), mul_assoc, ← Real.exp_add]
    have harg : -(c * x) + θ * x = (θ - c) * x := by ring
    rw [harg]
  · simp [exponentialPDFReal, gammaPDFReal, hx]

/-- The exponential moment of order `θ` is integrable below the rate. -/
lemma integrable_exp_expMeasure {c θ : ℝ} (hc : 0 < c) (hθ : θ < c) :
    Integrable (fun x => exp (θ * x)) (expMeasure c) := by
  rw [integrable_expMeasure_iff hc, density_exp_eq_indicator,
    integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => exp (-x)) 0
    (sub_pos.2 hθ)).2 (by
      simpa using Real.GammaIntegral_convergent (s := 1) one_pos)
  refine IntegrableOn.congr_fun (h.const_mul c) (fun x _ => ?_) measurableSet_Ioi
  congr 2
  ring

/-- The moment-generating function of an exponential law. -/
lemma integral_exp_expMeasure {c θ : ℝ} (hc : 0 < c) (hθ : θ < c) :
    (∫ x, exp (θ * x) ∂expMeasure c) = c / (c - θ) := by
  rw [integral_expMeasure hc]
  rw [show (fun x => exponentialPDFReal c x * exp (θ * x)) =
      (Ici 0).indicator (fun x : ℝ => c * exp ((θ - c) * x)) by
    simpa only [mul_comm] using (density_exp_eq_indicator (c := c) (θ := θ))]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := c - θ)
    one_pos (sub_pos.2 hθ)
  have heq : (fun x : ℝ => exp ((θ - c) * x)) = fun x => x ^ (1 - 1 : ℝ) * exp (-((c - θ) * x)) := by
    funext x
    simp only [sub_self, rpow_zero, one_mul]
    congr 1
    ring
  rw [heq, h]
  simp [div_eq_mul_inv]


/-- Exponential samples are almost surely positive. -/
lemma ae_exp_pos {c : ℝ} (hc : 0 < c) : ∀ᵐ x ∂expMeasure c, 0 < x := by
  let _ := isProbabilityMeasure_expMeasure hc
  have h := ofReal_cdf (expMeasure c) 0
  rw [cdf_expMeasure_eq hc] at h
  have hnull : expMeasure c (Iic 0) = 0 := by simpa using h.symm
  change Ioi 0 ∈ ae (expMeasure c)
  rw [mem_ae_iff, compl_Ioi]
  exact hnull

private lemma prod_real_eq_integral_sections {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
    ((expMeasure c).prod (expMeasure d)).real A =
      ∫ x, (expMeasure d).real ((Prod.mk x) ⁻¹' A) ∂expMeasure c := by
  let _ := isProbabilityMeasure_expMeasure hc
  let _ := isProbabilityMeasure_expMeasure hd
  rw [← integral_indicator_one hA]
  change (∫ z, A.indicator (fun _ => (1 : ℝ)) z ∂(expMeasure c).prod (expMeasure d)) = _
  rw [integral_prod _ ((integrable_const 1).indicator hA)]
  congr 1
  funext x
  exact integral_indicator_one (hA.preimage (by fun_prop))

private lemma expMeasure_real_race_section {d x t : ℝ} (hd : 0 < d) (_ht : 0 ≤ t) :
    (expMeasure d).real {y | x < y ∧ t < y - x} =
      exp (-d * max 0 (max x (x + t))) := by
  rw [measureReal_congr (s := {y | x < y ∧ t < y - x})
    (t := Ioi (max 0 (max x (x + t)))) ?_]
  · exact expMeasure_real_Ioi hd (le_max_left _ _)
  · filter_upwards [ae_exp_pos hd] with y hy
    simp only [mem_Ioi]
    apply propext
    constructor
    · intro h
      exact max_lt hy (max_lt h.1 (by linarith [h.2]))
    · intro h
      have hx : max x (x + t) < y := (le_max_right 0 _).trans_lt h
      exact ⟨(le_max_left _ _).trans_lt hx, by
        have hxt := (le_max_right _ _).trans_lt hx
        linarith⟩

/-- Joint tail of the residual after the first of two independent exponential clocks. -/
lemma exp_prod_real_race {c d t : ℝ} (hc : 0 < c) (hd : 0 < d) (ht : 0 ≤ t) :
    ((expMeasure c).prod (expMeasure d)).real {z | z.1 < z.2 ∧ t < z.2 - z.1} =
      c / (c + d) * exp (-d * t) := by
  have hA : MeasurableSet {z : ℝ × ℝ | z.1 < z.2 ∧ t < z.2 - z.1} := by measurability
  rw [prod_real_eq_integral_sections hc hd _ hA]
  change (∫ x, (expMeasure d).real {y | x < y ∧ t < y - x} ∂expMeasure c) = _
  simp_rw [expMeasure_real_race_section hd ht]
  calc
    (∫ x, exp (-d * max 0 (max x (x + t))) ∂expMeasure c) =
        ∫ _x, exp (-d * t) * exp (-d * _x) ∂expMeasure c := by
      apply integral_congr_ae
      filter_upwards [ae_exp_pos hc] with x hx
      have hxi : max x (x + t) = x + t := max_eq_right (by linarith)
      have hmax : max 0 (max x (x + t)) = x + t := by
        rw [hxi, max_eq_right (by linarith)]
      rw [hmax, ← Real.exp_add]
      congr 1
      ring
    _ = exp (-d * t) * ∫ x, exp (-d * x) ∂expMeasure c := integral_const_mul _ _
    _ = c / (c + d) * exp (-d * t) := by
      rw [integral_exp_expMeasure hc (by linarith : -d < c)]
      ring

/-- The first of two independent exponential clocks wins with probability `c / (c + d)`. -/
lemma exp_prod_real_lt {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ((expMeasure c).prod (expMeasure d)).real {z | z.1 < z.2} = c / (c + d) := by
  simpa using (exp_prod_real_race hc hd (t := 0) le_rfl)

/-- Tail of the minimum of two independent exponential clocks. -/
lemma exp_prod_real_min_tail {c d t : ℝ} (hc : 0 < c) (hd : 0 < d) (ht : 0 ≤ t) :
    ((expMeasure c).prod (expMeasure d)).real {z | t < min z.1 z.2} =
      exp (-(c + d) * t) := by
  let _ := isProbabilityMeasure_expMeasure hc
  let _ := isProbabilityMeasure_expMeasure hd
  have hset : {z : ℝ × ℝ | t < min z.1 z.2} = Ioi t ×ˢ Ioi t := by
    ext z
    simp [lt_min_iff]
  rw [hset, measureReal_prod_prod, expMeasure_real_Ioi hc ht, expMeasure_real_Ioi hd ht,
    ← Real.exp_add]
  congr 1
  ring

/-- The minimum of two independent exponential clocks has exponential law with rate `c + d`. -/
lemma exp_prod_map_min {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ((expMeasure c).prod (expMeasure d)).map (fun z => min z.1 z.2) = expMeasure (c + d) := by
  let _ := isProbabilityMeasure_expMeasure hc
  let _ := isProbabilityMeasure_expMeasure hd
  let _ := isProbabilityMeasure_expMeasure (add_pos hc hd)
  apply Measure.eq_of_cdf
  ext t
  rw [cdf_eq_real, map_measureReal_apply (by fun_prop : Measurable (fun z : ℝ × ℝ => min z.1 z.2))
    measurableSet_Iic, cdf_expMeasure_eq (add_pos hc hd)]
  by_cases ht : 0 ≤ t
  · rw [← compl_Ioi, Set.preimage_compl, measureReal_compl
      (measurableSet_Ioi.preimage (by fun_prop : Measurable (fun z : ℝ × ℝ => min z.1 z.2))),
      probReal_univ]
    change 1 - ((expMeasure c).prod (expMeasure d)).real {z | t < min z.1 z.2} = _
    rw [exp_prod_real_min_tail hc hd ht, ite_eq_left ht]
    simp only [neg_mul]
  · rw [ite_eq_right ht]
    have hpos : ∀ᵐ z ∂(expMeasure c).prod (expMeasure d), 0 < min z.1 z.2 := by
      change ∀ᵐ z ∂(expMeasure c).prod (expMeasure d), z ∈ {z : ℝ × ℝ | 0 < min z.1 z.2}
      rw [Measure.ae_prod_mem_iff_ae_ae_mem (by measurability : MeasurableSet {z : ℝ × ℝ |
        0 < min z.1 z.2})]
      filter_upwards [ae_exp_pos hc] with x hx
      filter_upwards [ae_exp_pos hd] with y hy
      exact lt_min hx hy
    have hnot : ∀ᵐ z ∂(expMeasure c).prod (expMeasure d), ¬min z.1 z.2 ≤ t := by
      filter_upwards [hpos] with z hz
      linarith
    have hnull : ((expMeasure c).prod (expMeasure d))
        {z | min z.1 z.2 ≤ t} = 0 := by
      simpa only [ae_iff, Classical.not_not] using hnot
    change (((expMeasure c).prod (expMeasure d)) {z | min z.1 z.2 ≤ t}).toReal = 0
    rw [hnull]
    rfl

/-- The minimum of independent exponential random variables has the summed rate. -/
lemma indepFun_hasLaw_min {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U V : Ω → ℝ} {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hUV : IndepFun U V P) (hU : HasLaw U (expMeasure c) P)
    (hV : HasLaw V (expMeasure d) P) :
    HasLaw (fun ω => min (U ω) (V ω)) (expMeasure (c + d)) P := by
  have hp := IndepFun.hasLaw_prod hU hV hUV
  have hm : HasLaw (fun z : ℝ × ℝ => min z.1 z.2) (expMeasure (c + d))
      ((expMeasure c).prod (expMeasure d)) :=
    ⟨by fun_prop, exp_prod_map_min hc hd⟩
  exact hm.fun_comp hp

/-- The probability that the clock of rate `c` wins an independent exponential race. -/
lemma indepFun_real_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U V : Ω → ℝ} {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hUV : IndepFun U V P) (hU : HasLaw U (expMeasure c) P)
    (hV : HasLaw V (expMeasure d) P) :
    P.real {ω | U ω < V ω} = c / (c + d) := by
  have hp := IndepFun.hasLaw_prod hU hV hUV
  rw [hp.measureReal_eq (by measurability : MeasurableSet {z : ℝ × ℝ | z.1 < z.2})]
  exact exp_prod_real_lt hc hd

/-- Joint probability that the first clock wins and its residual exceeds `t`. -/
lemma indepFun_real_race {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U V : Ω → ℝ} {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hUV : IndepFun U V P) (hU : HasLaw U (expMeasure c) P)
    (hV : HasLaw V (expMeasure d) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | U ω < V ω ∧ t < V ω - U ω} = c / (c + d) * exp (-d * t) := by
  have hp := IndepFun.hasLaw_prod hU hV hUV
  rw [hp.measureReal_eq (by measurability : MeasurableSet {z : ℝ × ℝ |
    z.1 < z.2 ∧ t < z.2 - z.1})]
  exact exp_prod_real_race hc hd ht

/-- Integrability of an exponential moment on a general probability space. -/
lemma hasLaw_integrable_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {c θ : ℝ} (hc : 0 < c) (hθ : θ < c) (hU : HasLaw U (expMeasure c) P) :
    Integrable (fun ω => exp (θ * U ω)) P := by
  simpa only [Function.comp_def] using hU.integrable_comp (integrable_exp_expMeasure hc hθ)

/-- Moment-generating function of an exponential random variable. -/
lemma hasLaw_integral_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {c θ : ℝ} (hc : 0 < c) (hθ : θ < c) (hU : HasLaw U (expMeasure c) P) :
    (∫ ω, exp (θ * U ω) ∂P) = c / (c - θ) := by
  rw [← integral_exp_expMeasure hc hθ]
  simpa only [Function.comp_def] using hU.integral_comp
    (integrable_exp_expMeasure hc hθ).aestronglyMeasurable

/-- Scaling a unit-rate exponential by `1 / c` gives an exponential of rate `c`. -/
lemma expMeasure_one_map_div {c : ℝ} (hc : 0 < c) :
    (expMeasure 1).map (fun x => x / c) = expMeasure c := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) one_pos
  let _ := isProbabilityMeasure_expMeasure hc
  apply Measure.eq_of_cdf
  ext t
  have hpre : (fun x : ℝ => x / c) ⁻¹' Iic t = Iic (t * c) := by
    ext x
    exact div_le_iff₀ hc
  rw [cdf_eq_real, map_measureReal_apply (by fun_prop : Measurable (fun x : ℝ => x / c))
    measurableSet_Iic, hpre, ← cdf_eq_real, cdf_expMeasure_eq one_pos, cdf_expMeasure_eq hc]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht, ite_eq_left (mul_nonneg ht hc.le)]
    congr 3
    ring
  · have htc : ¬0 ≤ t * c := fun h => ht ((mul_nonneg_iff_of_pos_right hc).1 h)
    rw [ite_eq_right ht, ite_eq_right htc]

end ChaseEscape.Exp
