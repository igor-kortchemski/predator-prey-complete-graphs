module

public import ChaseEscape.Clocks
import ChaseEscape.Calc.Exp
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The exponential comparison in Lemma 4.3

For each positive second coordinate, the comparison event cuts out an interval in the first
coordinate. Rescaling those intervals to the unit interval gives a common integral formula
for the probability asymptotic and the conditional laws.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Set Real
open scoped ENNReal

namespace ChaseEscape.Est

/-- The law of the pair `(ℰ, ℰ̄)` of Lemma 4.3: the same body as the public `ChaseEscape.pairLaw`
(restated here because the statement file imports the proof modules). -/
@[expose] noncomputable def pairLaw : Measure (ℝ × ℝ) := (expMeasure 1).prod (expMeasure 1)

/-- The event of Lemma 4.3: the same body as the public `ChaseEscape.eventUV`. -/
@[expose] def eventUV (lam a b : ℝ) : Set (ℝ × ℝ) :=
  {z | (1 + a / z.2) ^ (1 / lam) < 1 + b / z.1}

private local instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

private local instance : IsProbabilityMeasure pairLaw :=
  show IsProbabilityMeasure ((expMeasure 1).prod (expMeasure 1)) from inferInstance

private noncomputable def cut (p a b d y : ℝ) : ℝ :=
  b / (d * (1 + a / y) ^ p - 1)

private def window (p a b d : ℝ) : Set (ℝ × ℝ) :=
  {z | d * (1 + a / z.2) ^ p < 1 + b / z.1}

private theorem measurable_cut (p a b d : ℝ) : Measurable (cut p a b d) := by
  unfold cut
  fun_prop

private theorem measurableSet_window (p a b d : ℝ) : MeasurableSet (window p a b d) := by
  unfold window
  measurability

private theorem denom_pos {p a d y : ℝ} (hp : 0 < p) (ha : 0 < a) (hd : 1 ≤ d)
    (hy : 0 < y) : 0 < d * (1 + a / y) ^ p - 1 := by
  have ht := one_lt_rpow (lt_add_of_pos_right 1 (div_pos ha hy)) hp
  have hh : 1 < d * (1 + a / y) ^ p := by
    calc
      1 < (1 + a / y) ^ p := ht
      _ = 1 * (1 + a / y) ^ p := (one_mul _).symm
      _ ≤ d * (1 + a / y) ^ p := mul_le_mul_of_nonneg_right hd (by positivity)
  linarith

private theorem cut_pos {p a b d y : ℝ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (hd : 1 ≤ d) (hy : 0 < y) : 0 < cut p a b d y :=
  div_pos hb (denom_pos hp ha hd hy)

private theorem mem_window_iff {p a b d x y : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hd : 1 ≤ d) (hx : 0 < x) (hy : 0 < y) :
    (x, y) ∈ window p a b d ↔ x < cut p a b d y := by
  change _ < 1 + b / x ↔ x < b / _
  rw [lt_div_iff₀ (denom_pos hp ha hd hy), ← lt_div_iff₀' hx]
  constructor <;> intro h <;> linarith

private theorem ae_pair_pos : ∀ᵐ z ∂pairLaw, 0 < z.1 ∧ 0 < z.2 := by
  change ∀ᵐ z ∂(expMeasure 1).prod (expMeasure 1), 0 < z.1 ∧ 0 < z.2
  rw [Measure.ae_prod_iff_ae_ae (by measurability)]
  filter_upwards [Exp.ae_exp_pos (c := 1) one_pos] with x hx
  filter_upwards [Exp.ae_exp_pos (c := 1) one_pos] with y hy
  exact ⟨hx, hy⟩

private theorem cut_div_le {p a b d y : ℝ} (hp : 1 ≤ p) (ha : 0 < a) (hb : 0 < b)
    (hd : 1 ≤ d) (hy : 0 < y) : cut p a b d y / (b / a ^ p) ≤ y ^ p := by
  have hD := denom_pos (zero_lt_one.trans_le hp) ha hd hy
  have hA : 0 < a ^ p := rpow_pos_of_pos ha _
  have hY : 0 < y ^ p := rpow_pos_of_pos hy _
  have hbase := add_rpow_le_rpow_add zero_le_one (div_nonneg ha.le hy.le) hp
  rw [one_rpow, div_rpow ha.le hy.le] at hbase
  have hd' : (1 + a / y) ^ p ≤ d * (1 + a / y) ^ p := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hd
      (rpow_nonneg (by positivity : 0 ≤ 1 + a / y) p)
  have hcancel : cut p a b d y / (b / a ^ p) = a ^ p / (d * (1 + a / y) ^ p - 1) := by
    unfold cut
    field_simp
  rw [hcancel, div_le_iff₀ hD, ← div_le_iff₀' hY]
  linarith

private theorem cut_div_limit {p : ℝ} {a d : ℕ → ℝ} (hp : 0 < p)
    (ha : ∀ n, 0 < a n) (haTop : Tendsto a atTop atTop)
    (hd₁ : Tendsto d atTop (𝓝 1)) (b : ℕ → ℝ) (hb : ∀ n, 0 < b n)
    {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n => cut p (a n) (b n) (d n) y / (b n / (a n) ^ p))
      atTop (𝓝 (y ^ p)) := by
  have hi := haTop.inv_tendsto_atTop
  have hpa := ((tendsto_rpow_atTop hp).comp haTop).inv_tendsto_atTop
  have hsum : Tendsto (fun n => (a n)⁻¹ + y⁻¹) atTop (𝓝 (0 + y⁻¹)) :=
    hi.add tendsto_const_nhds
  have hpow : Tendsto (fun n => ((a n)⁻¹ + y⁻¹) ^ p) atTop (𝓝 ((y⁻¹) ^ p)) := by
    rw [zero_add] at hsum
    exact (continuousAt_rpow_const _ _ (Or.inl (inv_ne_zero hy.ne'))).tendsto.comp hsum
  have hD := (hd₁.mul hpow).sub hpa
  simp only [one_mul, sub_zero, inv_rpow hy.le] at hD
  have hh := hD.inv₀ (inv_ne_zero (rpow_pos_of_pos hy p).ne')
  rw [inv_inv] at hh
  refine hh.congr fun n => ?_
  have hAp := rpow_pos_of_pos (ha n) p
  have hbase : 1 + a n / y = a n * ((a n)⁻¹ + y⁻¹) := by
    rw [mul_add, mul_inv_cancel₀ (ha n).ne', div_eq_mul_inv]
  have hnorm :
      (d n * (1 + a n / y) ^ p - 1) / (a n) ^ p =
        d n * ((a n)⁻¹ + y⁻¹) ^ p - ((a n) ^ p)⁻¹ := by
    rw [hbase, mul_rpow (ha n).le (add_nonneg (inv_nonneg.mpr (ha n).le)
      (inv_nonneg.mpr hy.le)), sub_div, ← mul_assoc, mul_right_comm (d n),
      mul_div_cancel_right₀ _ hAp.ne', one_div]
  change (d n * ((a n)⁻¹ + y⁻¹) ^ p - ((a n) ^ p)⁻¹)⁻¹ = _
  rw [← hnorm, inv_div, cut, div_div_div_cancel_left' _ _ (hb n).ne']


private noncomputable def unitLaw : Measure ℝ := volume.restrict (Icc 0 1)

private local instance : IsProbabilityMeasure unitLaw := by
  constructor
  simp [unitLaw, Real.volume_Icc]

private theorem ae_unit : ∀ᵐ u ∂unitLaw, u ∈ Icc 0 1 :=
  ae_restrict_mem measurableSet_Icc

private noncomputable def scale (p a b : ℝ) : ℝ := b / a ^ p

private noncomputable def weight (p a b d : ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  cut p a b d z.2 / scale p a b * (exp (-(cut p a b d z.2 * (1 - z.1))) * f z.1)

private theorem measurable_weight (p a b d : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (weight p a b d f) := by
  have hc : Measurable (fun z : ℝ × ℝ => cut p a b d z.2) :=
    (measurable_cut p a b d).comp measurable_snd
  unfold weight
  fun_prop

private theorem ae_weight_bound {p a b d C : ℝ} {f : ℝ → ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hb : 0 < b) (hd : 1 ≤ d)
    (hfC : ∀ u ∈ Icc (0 : ℝ) 1, ‖f u‖ ≤ C) :
    ∀ᵐ z ∂unitLaw.prod (expMeasure 1), ‖weight p a b d f z‖ ≤ C * |z.2| ^ p := by
  have hu := (measurePreserving_fst (μ := unitLaw) (ν := expMeasure 1)).quasiMeasurePreserving.ae ae_unit
  have hy := (measurePreserving_snd (μ := unitLaw) (ν := expMeasure 1)).quasiMeasurePreserving.ae
    (Exp.ae_exp_pos (c := 1) one_pos)
  filter_upwards [hu, hy] with z hz hyz
  have hc := cut_pos (zero_lt_one.trans_le hp) ha hb hd hyz
  have hs : 0 < scale p a b := div_pos hb (rpow_pos_of_pos ha p)
  have he : exp (-(cut p a b d z.2 * (1 - z.1))) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le (sub_nonneg.mpr hz.2)))
  rw [weight, norm_mul, norm_mul, Real.norm_of_nonneg (div_nonneg hc.le hs.le),
    Real.norm_of_nonneg (exp_pos _).le, abs_of_pos hyz, mul_comm C]
  exact mul_le_mul (cut_div_le hp ha hb hd hyz)
    ((mul_le_mul he (hfC z.1 hz) (norm_nonneg _) zero_le_one).trans_eq (one_mul C))
    (mul_nonneg (exp_pos _).le (norm_nonneg _)) (rpow_nonneg hyz.le _)

private theorem integrable_bound {p C : ℝ} (hp : -1 < p) :
    Integrable (fun z : ℝ × ℝ => C * |z.2| ^ p) (unitLaw.prod (expMeasure 1)) :=
  measurePreserving_snd.integrable_comp_of_integrable
    ((Exp.integrable_exp_rpow one_pos hp).const_mul C)

private theorem integral_section {k : ℝ} (hk : 0 < k) (f : ℝ → ℝ) :
    (∫ x, (Ioo 0 k).indicator (fun x => f (1 - x / k)) x ∂expMeasure 1) =
      k * ∫ u, exp (-(k * (1 - u))) * f u ∂unitLaw := by
  rw [Exp.integral_expMeasure one_pos]
  have hEq : (fun x => exponentialPDFReal 1 x *
      (Ioo 0 k).indicator (fun x => f (1 - x / k)) x) =
      (Ioo 0 k).indicator (fun x => exp (-x) * f (1 - x / k)) := by
    funext x
    by_cases hx : x ∈ Ioo 0 k
    · have hxp : 0 ≤ x := hx.1.le
      simp [indicator_of_mem hx, exponentialPDFReal, gammaPDFReal, hxp]
    · simp [indicator_of_notMem hx]
  rw [hEq, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hk.le]
  change _ = k * ∫ u in Icc (0 : ℝ) 1, _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let g : ℝ → ℝ := fun x => exp (-x) * f (1 - x / k)
  have hsub := intervalIntegral.smul_integral_comp_mul_left g (a := 0) (b := 1) k
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  change (∫ x in 0..k, g x) = _
  rw [← hsub]
  congr 1
  let h : ℝ → ℝ := fun u => exp (-(k * (1 - u))) * f u
  have hreflect := intervalIntegral.integral_comp_sub_left h (a := 0) (b := 1) 1
  simp only [sub_self, sub_zero] at hreflect
  rw [← hreflect]
  congr 1
  funext u
  simp [g, h, mul_div_cancel_left₀ u hk.ne']

private noncomputable def test (p a b d : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ z in window p a b d, f (1 - z.1 / cut p a b d z.2) ∂pairLaw

private theorem test_div_eq {p a b d C : ℝ} {f : ℝ → ℝ} (hp : 1 ≤ p) (ha : 0 < a)
    (hb : 0 < b) (hd : 1 ≤ d) (hC : 0 ≤ C) (hf : Measurable f)
    (hfC : ∀ u ∈ Icc (0 : ℝ) 1, ‖f u‖ ≤ C) :
    test p a b d f / scale p a b = ∫ z, weight p a b d f z ∂unitLaw.prod (expMeasure 1) := by
  let W := window p a b d
  let G : ℝ × ℝ → ℝ := fun z => f (1 - z.1 / cut p a b d z.2)
  have hW : MeasurableSet W := measurableSet_window p a b d
  have hG : Measurable G := by
    have hc : Measurable (fun z : ℝ × ℝ => cut p a b d z.2) :=
      (measurable_cut p a b d).comp measurable_snd
    fun_prop
  have hGp : Integrable (W.indicator G) pairLaw := by
    refine (integrable_const C).mono' (hG.indicator hW).aestronglyMeasurable ?_
    filter_upwards [ae_pair_pos] with z hz
    by_cases hzW : z ∈ W
    · rw [indicator_of_mem hzW]
      have hcut := cut_pos (zero_lt_one.trans_le hp) ha hb hd hz.2
      have hlt := (mem_window_iff (zero_lt_one.trans_le hp) ha hd hz.1 hz.2).1 hzW
      have hdiv := (div_lt_one hcut).2 hlt
      exact hfC _ ⟨by linarith, sub_le_self _ (div_nonneg hz.1.le hcut.le)⟩
    · simpa [indicator_of_notMem hzW] using hC
  have hWeight : Integrable (weight p a b d f) (unitLaw.prod (expMeasure 1)) :=
    (integrable_bound (C := C) (by linarith)).mono'
      (measurable_weight p a b d hf).aestronglyMeasurable
      (ae_weight_bound hp ha hb hd hfC)
  change (∫ z in W, G z ∂pairLaw) / _ = _
  rw [← integral_indicator hW, div_eq_inv_mul, ← integral_const_mul]
  change (∫ z, (scale p a b)⁻¹ * W.indicator G z ∂(expMeasure 1).prod (expMeasure 1)) = _
  rw [integral_prod_symm _ (hGp.const_mul _), integral_prod_symm _ hWeight]
  apply integral_congr_ae
  filter_upwards [Exp.ae_exp_pos (c := 1) one_pos] with y hy
  rw [integral_const_mul]
  have hsection : (fun x => W.indicator G (x, y)) =ᵐ[expMeasure 1]
      (Ioo 0 (cut p a b d y)).indicator (fun x => f (1 - x / cut p a b d y)) := by
    filter_upwards [Exp.ae_exp_pos (c := 1) one_pos] with x hx
    have hmem : (x, y) ∈ W ↔ x ∈ Ioo 0 (cut p a b d y) := by
      rw [mem_window_iff (zero_lt_one.trans_le hp) ha hd hx hy, mem_Ioo, and_iff_right hx]
    by_cases h : (x, y) ∈ W
    · simp [indicator_of_mem h, indicator_of_mem (hmem.1 h), G]
    · simp [indicator_of_notMem h, indicator_of_notMem (mt hmem.2 h)]
  rw [integral_congr_ae hsection, integral_section
    (cut_pos (zero_lt_one.trans_le hp) ha hb hd hy)]
  simp only [weight, integral_const_mul, div_eq_mul_inv]
  ring

private theorem test_limit {p C : ℝ} {a b d : ℕ → ℝ} {f : ℝ → ℝ}
    (hp : 1 ≤ p) (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hd : ∀ n, 1 ≤ d n)
    (haTop : Tendsto a atTop atTop) (hd₁ : Tendsto d atTop (𝓝 1))
    (hs : Tendsto (fun n => scale p (a n) (b n)) atTop (𝓝 0))
    (hC : 0 ≤ C) (hf : Measurable f) (hfC : ∀ u ∈ Icc (0 : ℝ) 1, ‖f u‖ ≤ C) :
    Tendsto (fun n => test p (a n) (b n) (d n) f / scale p (a n) (b n)) atTop
      (𝓝 (Gamma (1 + p) * ∫ u, f u ∂unitLaw)) := by
  have hfun : (∫ z, f z.1 * |z.2| ^ p ∂unitLaw.prod (expMeasure 1)) =
      Gamma (1 + p) * ∫ u, f u ∂unitLaw := by
    rw [integral_prod_mul f (fun y : ℝ => |y| ^ p), mul_comm,
      Exp.integral_exp_rpow one_pos (by linarith : -1 < p)]
    simp [add_comm]
  rw [← hfun]
  simp_rw [test_div_eq hp (ha _) (hb _) (hd _) hC hf hfC]
  refine tendsto_integral_filter_of_dominated_convergence (fun z : ℝ × ℝ => C * |z.2| ^ p)
    (.of_forall fun n => (measurable_weight p (a n) (b n) (d n) hf).aestronglyMeasurable)
    (.of_forall fun n => ae_weight_bound hp (ha n) (hb n) (hd n) hfC)
    (integrable_bound (by linarith)) ?_
  have hy := (measurePreserving_snd (μ := unitLaw) (ν := expMeasure 1)).quasiMeasurePreserving.ae
    (Exp.ae_exp_pos (c := 1) one_pos)
  filter_upwards [hy] with z hz
  have hk := cut_div_limit (zero_lt_one.trans_le hp) ha haTop hd₁ b hb hz
  change Tendsto (fun n => cut p (a n) (b n) (d n) z.2 / scale p (a n) (b n))
    atTop (𝓝 (z.2 ^ p)) at hk
  have hk₀ : Tendsto (fun n => cut p (a n) (b n) (d n) z.2) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hk.mul hs).congr (fun n =>
      div_mul_cancel₀ _ (div_pos (hb n) (rpow_pos_of_pos (ha n) p)).ne')
  have he := ((hk₀.mul_const (1 - z.1)).neg.rexp).mul_const (f z.1)
  simpa [weight, abs_of_pos hz, mul_comm] using hk.mul he

private theorem scale_equiv {p : ℝ} {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (haN : a ~[atTop] fun n => (n : ℝ)) (hbN : b ~[atTop] fun n => (n : ℝ)) :
    (fun n => scale p (a n) (b n)) ~[atTop] fun n => (n : ℝ) ^ (1 - p) := by
  have hn : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact_mod_cast hn
  have ha' := (isEquivalent_iff_tendsto_one (hn.mono fun _ h => h.ne')).1 haN
  have hb' := (isEquivalent_iff_tendsto_one (hn.mono fun _ h => h.ne')).1 hbN
  have hp' : Tendsto (fun n => (a n / (n : ℝ)) ^ p) atTop (𝓝 1) := by
    simpa only [one_rpow, Function.comp_def, Pi.div_apply] using
      (continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp ha'
  refine (isEquivalent_iff_tendsto_one (hn.mono fun _ h => (rpow_pos_of_pos h _).ne')).2 ?_
  simpa only [one_div, inv_one] using (hb'.div hp' one_ne_zero).congr' (by
    filter_upwards [hn] with n hn
    change (b n / (n : ℝ)) / (a n / (n : ℝ)) ^ p =
      scale p (a n) (b n) / (n : ℝ) ^ (1 - p)
    rw [scale, div_rpow (ha n).le hn.le, rpow_sub hn, rpow_one]
    field_simp)

private theorem scale_tendsto_zero {p : ℝ} {a b : ℕ → ℝ} (hp : 1 < p)
    (hs : (fun n => scale p (a n) (b n)) ~[atTop] fun n => (n : ℝ) ^ (1 - p)) :
    Tendsto (fun n => scale p (a n) (b n)) atTop (𝓝 0) := by
  apply hs.symm.tendsto_nhds
  simpa only [neg_sub, Function.comp_def] using
    (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop

private theorem test_one (p a b d : ℝ) :
    test p a b d (fun _ => 1) = pairLaw.real (window p a b d) := by
  simp [test]

private theorem prob_window_limit {p : ℝ} {a b d : ℕ → ℝ} (hp : 1 < p)
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hd : ∀ n, 1 ≤ d n)
    (haN : a ~[atTop] fun n => (n : ℝ)) (hbN : b ~[atTop] fun n => (n : ℝ))
    (hd₁ : Tendsto d atTop (𝓝 1)) :
    Tendsto (fun n => pairLaw.real (window p (a n) (b n) (d n)) / (n : ℝ) ^ (1 - p))
      atTop (𝓝 (Gamma (1 + p))) := by
  have hs := scale_equiv (p := p) ha haN hbN
  have hs₀ := scale_tendsto_zero hp hs
  have ht := test_limit hp.le ha hb hd (haN.symm.tendsto_atTop tendsto_natCast_atTop_atTop)
    hd₁ hs₀ zero_le_one (f := fun _ => 1) measurable_const (by simp)
  simp only [test_one, integral_const, probReal_univ, smul_eq_mul, mul_one] at ht
  have hn : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 - p) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
  have ht' := ht.mul ((isEquivalent_iff_tendsto_one hn).1 hs)
  rw [mul_one] at ht'
  exact ht'.congr (fun n => div_mul_div_cancel₀
    (div_pos (hb n) (rpow_pos_of_pos (ha n) p)).ne')

private theorem exponent_gt_one {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    1 < 1 / lam := (lt_div_iff₀ h0).2 (by simpa)

private theorem window_one (lam a b : ℝ) : window (1 / lam) a b 1 = eventUV lam a b := by
  ext z
  simp [window, eventUV]

/-- The probability of the comparison event has the Gamma asymptotic in Lemma 4.3 (i). -/
theorem lemma4_3_i_proof (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (a b : ℕ → ℝ)
    (ha : ∀ N, 0 < a N) (hb : ∀ N, 0 < b N) (haN : a ~[atTop] fun N => (N : ℝ))
    (hbN : b ~[atTop] fun N => (N : ℝ)) :
    (fun N => pairLaw.real (eventUV lam (a N) (b N))) ~[atTop]
      fun N => Real.Gamma (1 + 1 / lam) / (N : ℝ) ^ (1 / lam - 1) := by
  have hp := exponent_gt_one h0 h1
  have hG : 0 < Gamma (1 + 1 / lam) := Gamma_pos_of_pos (by linarith)
  have ht := prob_window_limit hp ha hb (d := fun _ => 1) (by simp) haN hbN tendsto_const_nhds
  simp_rw [window_one] at ht
  have hn : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact_mod_cast hn
  apply (isEquivalent_iff_tendsto_one (hn.mono fun n hn =>
    (div_pos hG (rpow_pos_of_pos hn _)).ne')).2
  have h := ht.div_const (Gamma (1 + 1 / lam))
  rw [div_self hG.ne'] at h
  refine h.congr' ?_
  filter_upwards [hn] with n hn
  change pairLaw.real _ / (n : ℝ) ^ (1 - 1 / lam) / Gamma (1 + 1 / lam) =
    pairLaw.real _ / (Gamma (1 + 1 / lam) / (n : ℝ) ^ (1 / lam - 1))
  rw [show 1 - 1 / lam = -(1 / lam - 1) by ring, rpow_neg hn.le]
  ring

private theorem window_pos {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 < a) (hb : 0 < b) :
    0 < pairLaw.real (window p a b 1) := by
  have hs : 0 < scale p a b := div_pos hb (rpow_pos_of_pos ha p)
  have he := test_div_eq hp ha hb (le_refl 1) zero_le_one
    (f := fun _ => 1) measurable_const (by simp)
  rw [test_one] at he
  apply (div_pos_iff_of_pos_right hs).1
  rw [he]
  have hi : Integrable (weight p a b 1 (fun _ => 1)) (unitLaw.prod (expMeasure 1)) :=
    (integrable_bound (C := 1) (by linarith)).mono'
      (measurable_weight p a b 1 measurable_const).aestronglyMeasurable
      (ae_weight_bound hp ha hb (le_refl 1) (by simp))
  have hy := (measurePreserving_snd (μ := unitLaw) (ν := expMeasure 1)).quasiMeasurePreserving.ae
    (Exp.ae_exp_pos (c := 1) one_pos)
  have hpos : ∀ᵐ z ∂unitLaw.prod (expMeasure 1), 0 < weight p a b 1 (fun _ => 1) z := by
    filter_upwards [hy] with z hz
    have hc := cut_pos (zero_lt_one.trans_le hp) ha hb (le_refl 1) hz
    unfold weight
    positivity
  apply (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h => h.le) hi).2
  have hsupp : Function.support (weight p a b 1 (fun _ => 1)) =ᵐ[unitLaw.prod (expMeasure 1)] univ := by
    filter_upwards [hpos] with z hz
    simp [Function.mem_support, hz.ne']
  rw [measure_congr hsupp, measure_univ]
  exact zero_lt_one

private theorem abs_integrable_of_ae_unit {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Icc 0 1) : Integrable (fun x : ℝ => |x| ^ (1 : ℝ)) ν := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hν] with x hx
  simpa [abs_of_nonneg hx.1] using hx.2

/-- The conditional laws converge to the uniform law with first absolute moments. -/
theorem lemma4_3_ii_proof (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (a b : ℕ → ℝ)
    (ha : ∀ N, 0 < a N) (hb : ∀ N, 0 < b N) (haN : a ~[atTop] fun N => (N : ℝ))
    (hbN : b ~[atTop] fun N => (N : ℝ)) :
    ∃ (μs : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ),
      (∀ N, (μs N : Measure ℝ) = (pairLaw[|eventUV lam (a N) (b N)]).map
        (fun z => 1 + z.1 / b N - z.1 / b N * (1 + a N / z.2) ^ (1 / lam))) ∧
      (μ : Measure ℝ) = volume.restrict (Set.Icc 0 1) ∧ ConvInLp 1 μs μ := by
  let p := 1 / lam
  have hp : 1 < p := exponent_gt_one h0 h1
  let W n := window p (a n) (b n) 1
  let Z (n : ℕ) (z : ℝ × ℝ) := 1 - z.1 / cut p (a n) (b n) 1 z.2
  have hZ n : Measurable (Z n) := by
    have hc : Measurable (fun z : ℝ × ℝ => cut p (a n) (b n) 1 z.2) :=
      (measurable_cut p (a n) (b n) 1).comp measurable_snd
    fun_prop
  have hW n : MeasurableSet (W n) := measurableSet_window p (a n) (b n) 1
  have hpos n : 0 < pairLaw.real (W n) := window_pos hp.le (ha n) (hb n)
  have hne n : pairLaw (W n) ≠ 0 := by
    intro he
    simpa [Measure.real, he] using hpos n
  let ν (n : ℕ) : ProbabilityMeasure (ℝ × ℝ) :=
    ⟨pairLaw[|W n], cond_isProbabilityMeasure (hne n)⟩
  let μs (n : ℕ) := (ν n).map (Z n)
  let μ : ProbabilityMeasure ℝ := ⟨unitLaw, inferInstance⟩
  refine ⟨μs, μ, ?_, rfl, ?_⟩
  · intro n
    change (pairLaw[|W n]).map (Z n) = _
    rw [← window_one]
    congr 1
    funext z
    simp only [Z, cut, one_mul]
    rw [div_div_eq_mul_div]
    ring
  have hunit n : ∀ᵐ x ∂(μs n : Measure ℝ), x ∈ Icc 0 1 := by
    change ∀ᵐ x ∂(pairLaw[|W n]).map (Z n), x ∈ Icc 0 1
    apply (ae_map_iff (p := fun x : ℝ => x ∈ Icc 0 1) (hZ n).aemeasurable measurableSet_Icc).2
    filter_upwards [(cond_absolutelyContinuous (μ := pairLaw) (s := W n)).ae_le ae_pair_pos,
      ae_cond_mem (μ := pairLaw) (hW n)] with z hz hzW
    have hc := cut_pos (zero_lt_one.trans hp) (ha n) (hb n) (le_refl 1) hz.2
    have hlt := (mem_window_iff (zero_lt_one.trans hp) (ha n) (le_refl 1) hz.1 hz.2).1 hzW
    change 1 - z.1 / cut p (a n) (b n) 1 z.2 ∈ Icc (0 : ℝ) 1
    exact ⟨sub_nonneg.mpr ((div_lt_one hc).2 hlt).le,
      sub_le_self _ (div_nonneg hz.1.le hc.le)⟩
  have hscale := scale_tendsto_zero hp (scale_equiv (p := p) ha haN hbN)
  have htests {f : ℝ → ℝ} {C : ℝ} (hf : Measurable f) (hC : 0 ≤ C)
      (hfC : ∀ u ∈ Icc (0 : ℝ) 1, ‖f u‖ ≤ C) :
      Tendsto (fun n => ∫ x, f x ∂(μs n : Measure ℝ)) atTop (𝓝 (∫ x, f x ∂unitLaw)) := by
    have ht {g : ℝ → ℝ} {D : ℝ} (hg : Measurable g) (hD : 0 ≤ D)
        (hgD : ∀ u ∈ Icc (0 : ℝ) 1, ‖g u‖ ≤ D) :=
      test_limit hp.le ha hb (d := fun _ => 1) (fun _ => le_refl 1)
        (haN.symm.tendsto_atTop tendsto_natCast_atTop_atTop) tendsto_const_nhds
        hscale hD hg hgD
    have hmass := ht (g := fun _ => 1) measurable_const zero_le_one (by simp)
    simp only [test_one, integral_const, probReal_univ, smul_eq_mul, mul_one] at hmass
    have hG : 0 < Gamma (1 + p) := Gamma_pos_of_pos (by linarith)
    have h := (ht hf hC hfC).div hmass hG.ne'
    rw [mul_comm (Gamma (1 + p)), mul_div_cancel_right₀ _ hG.ne'] at h
    refine h.congr fun n => ?_
    change test p (a n) (b n) 1 f / scale p (a n) (b n) /
      (pairLaw.real (W n) / scale p (a n) (b n)) =
      ∫ x, f x ∂(pairLaw[|W n]).map (Z n)
    have hs : scale p (a n) (b n) ≠ 0 := (div_pos (hb n) (rpow_pos_of_pos (ha n) p)).ne'
    rw [div_div_div_cancel_right₀ hs,
      integral_map (hZ n).aemeasurable hf.aestronglyMeasurable, ProbabilityTheory.cond,
      integral_smul_measure,
      ENNReal.toReal_inv, smul_eq_mul, div_eq_inv_mul]
    rfl
  refine ⟨?_, fun n => abs_integrable_of_ae_unit (hunit n), abs_integrable_of_ae_unit ae_unit, ?_⟩
  · apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
    intro f
    exact htests f.continuous.measurable (norm_nonneg f) (fun u _ => f.norm_coe_le_norm u)
  · change Tendsto (fun n => ∫ x, |x| ^ (1 : ℝ) ∂(μs n : Measure ℝ)) atTop
      (𝓝 (∫ x, |x| ^ (1 : ℝ) ∂unitLaw))
    simpa only [rpow_one] using htests (f := fun x => |x|) (by fun_prop) zero_le_one
      (fun u hu => by simpa [abs_of_nonneg hu.1] using hu.2)

private theorem ae_ne_cut (p a b d : ℝ) :
    ∀ᵐ z ∂pairLaw, z.1 ≠ cut p a b d z.2 := by
  have hc : Measurable (fun z : ℝ × ℝ => cut p a b d z.2) :=
    (measurable_cut p a b d).comp measurable_snd
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 ≠ cut p a b d z.2} := by measurability
  change ∀ᵐ z ∂(expMeasure 1).prod (expMeasure 1), _
  rw [Measure.ae_prod_iff_ae_ae hm, Measure.ae_ae_comm hm]
  apply Eventually.of_forall
  intro y
  rw [ae_iff]
  simpa only [not_not, ofPred_eq_eq_singleton] using Exp.expMeasure_singleton 1 (cut p a b d y)

private theorem band_eq {p a b d : ℝ} (hp : 0 < p) (ha : 0 < a) (hd : 1 ≤ d) :
    pairLaw.real {z | (1 + b / z.1) / d ≤ (1 + a / z.2) ^ p ∧
        (1 + a / z.2) ^ p ≤ 1 + b / z.1} =
      pairLaw.real (window p a b 1) - pairLaw.real (window p a b d) := by
  have hdpos : 0 < d := zero_lt_one.trans_le hd
  have heq : ∀ᵐ z ∂pairLaw, (1 + a / z.2) ^ p ≠ 1 + b / z.1 := by
    filter_upwards [ae_pair_pos, ae_ne_cut p a b 1] with z hz hne he
    apply hne
    have hD := denom_pos hp ha (le_refl 1) hz.2
    have hD' : 0 < (1 + a / z.2) ^ p - 1 := by simpa only [one_mul] using hD
    simp only [cut, one_mul]
    apply (eq_div_iff hD'.ne').2
    have he' : (1 + a / z.2) ^ p - 1 = b / z.1 := by linarith
    rw [he', mul_div_cancel₀ _ hz.1.ne']
  have hbandeq :
      {z : ℝ × ℝ | (1 + b / z.1) / d ≤ (1 + a / z.2) ^ p ∧
        (1 + a / z.2) ^ p ≤ 1 + b / z.1} =ᵐ[pairLaw]
      window p a b 1 \ window p a b d := by
    filter_upwards [heq] with z hz
    simp only [mem_ofPred_eq, Set.mem_sdiff, window, one_mul, not_lt, div_le_iff₀ hdpos]
    rw [and_comm, mul_comm _ d]
    exact propext (and_congr (le_iff_lt_or_eq.trans (or_iff_left hz)) Iff.rfl)
  rw [measureReal_congr hbandeq, measureReal_sdiff' (measurableSet_window p a b d)]
  congr 1
  apply measureReal_congr
  filter_upwards [ae_pair_pos] with z hz
  have ht : 0 ≤ (1 + a / z.2) ^ p := rpow_nonneg (by have := hz.2; positivity) _
  have hdt : (1 + a / z.2) ^ p ≤ d * (1 + a / z.2) ^ p := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hd ht
  simp only [mem_union, window, mem_ofPred_eq, one_mul]
  exact propext (or_iff_left_of_imp (hdt.trans_lt ·))

/-- The probability of the shrinking comparison band is little-o in Lemma 4.3 (iii). -/
theorem lemma4_3_iii_proof (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (a b : ℕ → ℝ)
    (ha : ∀ N, 0 < a N) (hb : ∀ N, 0 < b N) (haN : a ~[atTop] fun N => (N : ℝ))
    (hbN : b ~[atTop] fun N => (N : ℝ)) :
    (fun N => pairLaw.real {z | (1 + b N / z.1) * Real.exp (-1 / Real.log N) ≤
        (1 + a N / z.2) ^ (1 / lam) ∧ (1 + a N / z.2) ^ (1 / lam) ≤ 1 + b N / z.1}) =o[atTop]
      fun N => (N : ℝ) ^ (1 - 1 / lam) := by
  let d : ℕ → ℝ := fun n => exp (1 / log n)
  have hd n : 1 ≤ d n := one_le_exp_iff.mpr (div_nonneg zero_le_one (log_natCast_nonneg n))
  have hd₁ : Tendsto d atTop (𝓝 1) := by
    simpa [d, one_div, Function.comp_def] using
      ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop).rexp
  have hp := exponent_gt_one h0 h1
  have hleft := prob_window_limit hp ha hb (d := fun _ => 1) (by simp) haN hbN tendsto_const_nhds
  have hright := prob_window_limit hp ha hb hd haN hbN hd₁
  apply (isLittleO_iff_tendsto' (g := fun n : ℕ => (n : ℝ) ^ (1 - 1 / lam)) (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact fun h => ((rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne' h).elim)).2
  have h := hleft.sub hright
  rw [sub_self] at h
  refine h.congr fun n => ?_
  rw [← sub_div, ← band_eq (zero_lt_one.trans hp) (ha n) (hd n)]
  simp only [d, div_eq_mul_inv, ← exp_neg, neg_mul, one_mul]

end ChaseEscape.Est
