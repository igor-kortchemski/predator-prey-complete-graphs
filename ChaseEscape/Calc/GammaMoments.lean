module

public import ChaseEscape.Calc.Exp

/-!
# Gamma moments for the exponential and ratio laws

The formulas use real powers of absolute values, matching the moment integrands of `ConvInLp`.
-/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace ChaseEscape.GammaMoments

open ChaseEscape.Exp

private lemma measurable_rpow (p : ℝ) : Measurable (fun x : ℝ => x ^ p) := by
  apply measurable_of_continuousOn_compl_singleton 0
  exact continuousOn_id.rpow_const fun x hx => Or.inl (by simpa using hx)

private lemma measurable_abs_rpow (p : ℝ) : Measurable (fun x : ℝ => |x| ^ p) := by
  apply measurable_of_continuousOn_compl_singleton 0
  exact continuousOn_id.abs.rpow_const fun x hx => Or.inl (abs_ne_zero.2 (by simpa using hx))

private lemma integral_exp_one_rpow {s : ℝ} (hs : -1 < s) :
    (∫ x, |x| ^ s ∂expMeasure 1) = Gamma (1 + s) := by
  rw [integral_exp_rpow one_pos hs]
  simp only [one_div, inv_one, one_rpow, one_mul]
  rw [add_comm s 1]

/-- Absolute moments of `expOne` are integrable above order `-1`. -/
lemma integrable_expOne_rpow {s : ℝ} (hs : -1 < s) :
    Integrable (fun x : ℝ => |x| ^ s) (expOne : Measure ℝ) := by
  exact integrable_exp_rpow one_pos hs

/-- The absolute `s`-moment of `expOne` is `Γ(1+s)`. -/
lemma integral_expOne_rpow {s : ℝ} (hs : -1 < s) :
    (∫ x, |x| ^ s ∂(expOne : Measure ℝ)) = Gamma (1 + s) := by
  change (∫ x, |x| ^ s ∂expMeasure 1) = _
  exact integral_exp_one_rpow hs

private lemma ae_prod_expOne_pos :
    ∀ᵐ z ∂(expMeasure 1).prod (expMeasure 1), 0 < z.1 ∧ 0 < z.2 := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) one_pos
  change ∀ᵐ z ∂(expMeasure 1).prod (expMeasure 1),
    z ∈ {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2}
  rw [Measure.ae_prod_mem_iff_ae_ae_mem (by measurability : MeasurableSet {z : ℝ × ℝ |
    0 < z.1 ∧ 0 < z.2})]
  filter_upwards [ae_exp_pos one_pos] with x hx
  filter_upwards [ae_exp_pos one_pos] with y hy
  exact ⟨hx, hy⟩

private lemma pow_exp_pow_eq {x lam p : ℝ} (hx : 0 < x) :
    |x ^ lam| ^ p = |x| ^ (p * lam) := by
  rw [Real.abs_rpow_of_nonneg hx.le, abs_of_pos hx]
  rw [← Real.rpow_mul hx.le]
  congr 1
  ring

private lemma ratio_rpow_eq {x b lam s : ℝ} (hx : 0 < x) (hb : 0 < b) :
    |x / b ^ (1 / lam)| ^ s = |x| ^ s * |b| ^ (-s / lam) := by
  rw [abs_of_pos (div_pos hx (Real.rpow_pos_of_pos hb _)), abs_of_pos hx, abs_of_pos hb,
    Real.div_rpow hx.le (Real.rpow_nonneg hb.le _) s]
  have hden : (b ^ (1 / lam)) ^ s = b ^ (s / lam) := by
    rw [← Real.rpow_mul hb.le]
    congr 1
    ring
  rw [hden, div_eq_mul_inv, ← Real.rpow_neg hb.le]
  congr 2
  ring

/-- Moments of the law of `Exp(1)^λ` are integrable when `pλ > -1`. -/
lemma integrable_powExpLaw_rpow {lam p : ℝ} (hp : -1 < p * lam) :
    Integrable (fun x : ℝ => |x| ^ p) (powExpLaw lam : Measure ℝ) := by
  change Integrable (fun x : ℝ => |x| ^ p)
    ((expMeasure 1).map (fun x => x ^ lam))
  rw [integrable_map_measure (measurable_abs_rpow _).aestronglyMeasurable (by fun_prop)]
  exact (integrable_exp_rpow one_pos hp).congr <| (ae_exp_pos one_pos).mono fun x hx =>
    (pow_exp_pow_eq hx).symm

/-- The `p`-moment of `Exp(1)^λ` is `Γ(1+pλ)`. -/
lemma integral_powExpLaw_rpow {lam p : ℝ} (hp : -1 < p * lam) :
    (∫ x, |x| ^ p ∂(powExpLaw lam : Measure ℝ)) = Gamma (1 + p * lam) := by
  change (∫ x, |x| ^ p ∂(expMeasure 1).map (fun x => x ^ lam)) = _
  rw [integral_map (by fun_prop : AEMeasurable (fun x : ℝ => x ^ lam) (expMeasure 1))
    (measurable_abs_rpow p).aestronglyMeasurable]
  calc
    (∫ x, |x ^ lam| ^ p ∂expMeasure 1) = ∫ x, |x| ^ (p * lam) ∂expMeasure 1 := by
      apply integral_congr_ae
      exact (ae_exp_pos one_pos).mono fun _ hx => pow_exp_pow_eq hx
    _ = Gamma (1 + p * lam) := integral_expOne_rpow hp

/-- Absolute moments of `X / B^(1/λ)` are integrable between `-1` and `λ`. -/
lemma integrable_expOfPowExpLaw_rpow {lam s : ℝ} (hlam : 0 < lam)
    (hs : -1 < s) (hsl : s < lam) :
    Integrable (fun x : ℝ => |x| ^ s) (expOfPowExpLaw lam : Measure ℝ) := by
  change Integrable (fun x : ℝ => |x| ^ s)
    (((expMeasure 1).prod (expMeasure 1)).map (fun z => z.1 / z.2 ^ (1 / lam)))
  rw [integrable_map_measure (measurable_abs_rpow _).aestronglyMeasurable (by fun_prop)]
  have hden : -1 < -s / lam := by
    rw [neg_div]
    linarith [(div_lt_one hlam).2 hsl]
  exact ((integrable_exp_rpow one_pos hs).mul_prod
    (integrable_exp_rpow one_pos hden)).congr <| ae_prod_expOne_pos.mono fun z hz =>
      (ratio_rpow_eq hz.1 hz.2).symm

/-- The `s`-moment of `X / B^(1/λ)` is `Γ(1+s) Γ(1-s/λ)` for `-1 < s < λ`. -/
lemma integral_expOfPowExpLaw_rpow {lam s : ℝ} (hlam : 0 < lam)
    (hs : -1 < s) (hsl : s < lam) :
    (∫ x, |x| ^ s ∂(expOfPowExpLaw lam : Measure ℝ)) =
      Gamma (1 + s) * Gamma (1 - s / lam) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) one_pos
  change (∫ x, |x| ^ s ∂((expMeasure 1).prod (expMeasure 1)).map
    (fun z => z.1 / z.2 ^ (1 / lam))) = _
  rw [integral_map (by fun_prop : AEMeasurable (fun z : ℝ × ℝ => z.1 / z.2 ^ (1 / lam))
    ((expMeasure 1).prod (expMeasure 1))) (measurable_abs_rpow s).aestronglyMeasurable]
  have hden : -1 < -s / lam := by
    rw [neg_div]
    linarith [(div_lt_one hlam).2 hsl]
  calc
    (∫ z, |z.1 / z.2 ^ (1 / lam)| ^ s ∂(expMeasure 1).prod (expMeasure 1)) =
        ∫ z, |z.1| ^ s * |z.2| ^ (-s / lam) ∂(expMeasure 1).prod (expMeasure 1) := by
      apply integral_congr_ae
      exact ae_prod_expOne_pos.mono fun _ hz => ratio_rpow_eq hz.1 hz.2
    _ = (∫ x, |x| ^ s ∂expMeasure 1) * ∫ b, |b| ^ (-s / lam) ∂expMeasure 1 :=
      integral_prod_mul (fun x : ℝ => |x| ^ s) (fun b : ℝ => |b| ^ (-s / lam))
    _ = Gamma (1 + s) * Gamma (1 - s / lam) := by
      rw [integral_exp_one_rpow hs, integral_exp_one_rpow hden]
      congr 2
      ring

private lemma not_integrable_exp_rpow_of_le {q : ℝ} (hq : q ≤ -1) :
    ¬ Integrable (fun x : ℝ => |x| ^ q) (expMeasure 1) := by
  intro hint
  have hw : Integrable (fun x => |x| ^ q * exponentialPDFReal 1 x) volume :=
    (integrable_expMeasure_iff one_pos _).1 hint
  have hscaled := (hw.integrableOn (s := Ioo 0 1)).const_mul (exp 1)
  have hi : IntegrableOn (fun x : ℝ => x ^ q) (Ioo 0 1) := by
    refine hscaled.mono' (measurable_rpow q).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hpow : 0 ≤ x ^ q := Real.rpow_nonneg hx.1.le _
    have hexp : 1 ≤ exp 1 * exp (-x) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith [hx.2])
    simp only [exponentialPDFReal, gammaPDFReal, hx.1.le, ite_true, rpow_one, Gamma_one,
      div_one, sub_self, rpow_zero, mul_one, one_mul, abs_of_pos hx.1]
    rw [Real.norm_eq_abs, abs_of_nonneg hpow]
    calc
      x ^ q = x ^ q * 1 := (mul_one _).symm
      _ ≤ x ^ q * (exp 1 * exp (-x)) := mul_le_mul_of_nonneg_left hexp hpow
      _ = exp 1 * (x ^ q * exp (-x)) := by ring
  exact hq.not_gt ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 hi)

/-- Moments of order at least `λ` of `X / B^(1/λ)` fail to be integrable. -/
lemma not_integrable_expOfPowExpLaw_rpow {lam p : ℝ} (hlam : 0 < lam) (hp : lam ≤ p) :
    ¬ Integrable (fun x : ℝ => |x| ^ p) (expOfPowExpLaw lam : Measure ℝ) := by
  intro hint
  let _ := isProbabilityMeasure_expMeasure (r := 1) one_pos
  change Integrable (fun x : ℝ => |x| ^ p)
    (((expMeasure 1).prod (expMeasure 1)).map (fun z => z.1 / z.2 ^ (1 / lam))) at hint
  have hcomp := (integrable_map_measure (measurable_abs_rpow p).aestronglyMeasurable (by fun_prop)).1 hint
  have hp0 : 0 < p := hlam.trans_le hp
  have hprod : Integrable (fun z : ℝ × ℝ => |z.1| ^ p * |z.2| ^ (-p / lam))
      ((expMeasure 1).prod (expMeasure 1)) :=
    hcomp.congr <| ae_prod_expOne_pos.mono fun z hz => ratio_rpow_eq hz.1 hz.2
  have hout := ((integrable_prod_iff' hprod.aestronglyMeasurable).1 hprod).2
  have hout' : Integrable (fun y => (∫ x, |x| ^ p ∂expMeasure 1) * |y| ^ (-p / lam))
      (expMeasure 1) := hout.congr <| (ae_exp_pos one_pos).mono fun y hy => by
    have heq (x : ℝ) : ‖|x| ^ p * |y| ^ (-p / lam)‖ = |x| ^ p * |y| ^ (-p / lam) := by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      positivity
    simp_rw [heq]
    exact integral_mul_const _ _
  have hC : (∫ x, |x| ^ p ∂expMeasure 1) ≠ 0 := by
    rw [integral_exp_one_rpow (by linarith)]
    exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hbad : Integrable (fun y : ℝ => |y| ^ (-p / lam)) (expMeasure 1) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.2 hC) _).1 hout'
  apply not_integrable_exp_rpow_of_le (q := -p / lam) ?_ hbad
  rw [neg_div]
  exact neg_le_neg ((le_div_iff₀ hlam).2 (by simpa using hp))

/-- The mean of `X / B^(1/λ)` is `Γ(1-1/λ)` when `λ > 1`. -/
lemma integral_expOfPowExpLaw_one {lam : ℝ} (hlam : 1 < lam) :
    (∫ x, |x| ∂(expOfPowExpLaw lam : Measure ℝ)) = Gamma (1 - 1 / lam) := by
  have h := integral_expOfPowExpLaw_rpow (lam := lam) (s := 1)
    (by linarith) (by norm_num) hlam
  have hg : Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      one_mul]
  simp only [Real.rpow_one] at h
  rw [one_add_one_eq_two, hg, one_mul] at h
  simpa using h

end ChaseEscape.GammaMoments
