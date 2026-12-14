module

public import ChaseEscape.Clocks
public import ChaseEscape.Calc.Exp
public import ChaseEscape.Yule.Renewal
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Tail and moment estimates for Lemma 4.2

Chernoff estimates for Gamma and Poisson variables, the resulting deviation bound for the
Poisson renewal time, and the uniform shifted Poisson moment estimate.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace ChaseEscape.Est

/-- The law `Gamma(N, 1)` of `τ_N`: the same body as the frozen `ChaseEscape.tauLaw` (restated here because
the statement file imports the proof modules). -/
@[expose] noncomputable def tauLaw (N : ℕ) : Measure ℝ := gammaMeasure N 1

private lemma density_gamma_exp_eq_indicator {a θ : ℝ} :
    (fun x => exp (θ * x) * gammaPDFReal a 1 x) =
      (Ici 0).indicator (fun x : ℝ => (1 / Gamma a) *
        (x ^ (a - 1) * exp ((θ - 1) * x))) := by
  funext x
  by_cases hx : 0 ≤ x
  · simp only [gammaPDFReal, hx, ite_true, one_rpow, one_mul]
    rw [Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx)]
    calc
      exp (θ * x) * (1 / Gamma a * x ^ (a - 1) * exp (-x)) =
          1 / Gamma a * (x ^ (a - 1) * (exp (θ * x) * exp (-x))) := by ring
      _ = 1 / Gamma a * (x ^ (a - 1) * exp ((θ - 1) * x)) := by
        rw [← Real.exp_add]
        congr 3
        ring
  · simp [gammaPDFReal, hx]

private lemma integrable_exp_gammaMeasure {a θ : ℝ} (ha : 0 < a) (hθ : θ < 1) :
    Integrable (fun x => exp (θ * x)) (gammaMeasure a 1) := by
  change Integrable _ (volume.withDensity
    (fun x => ENNReal.ofReal (gammaPDFReal a 1 x)))
  rw [integrable_withDensity_iff (measurable_gammaPDFReal a 1).ennreal_ofReal (.of_forall fun _ =>
    ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha one_pos _)]
  rw [show (fun x => exp (θ * x) * gammaPDFReal a 1 x) = _ from
      density_gamma_exp_eq_indicator,
    integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  refine Integrable.const_mul ?_ _
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1)
    (b := 1 - θ) (by linarith) one_pos (sub_pos.mpr hθ)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]
  congr 2
  ring

/-- The MGF of a rate-one Gamma law, below its rate. -/
private lemma integral_exp_gammaMeasure {a θ : ℝ} (ha : 0 < a) (hθ : θ < 1) :
    (∫ x, exp (θ * x) ∂gammaMeasure a 1) = (1 - θ) ^ (-a) := by
  change (∫ x, exp (θ * x) ∂volume.withDensity
    (fun x => ENNReal.ofReal (gammaPDFReal a 1 x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_gammaPDFReal a 1).ennreal_ofReal]
  · simp_rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha one_pos _), smul_eq_mul]
    rw [show (fun x => gammaPDFReal a 1 x * exp (θ * x)) = _ by
      simpa only [mul_comm] using (density_gamma_exp_eq_indicator (a := a) (θ := θ)),
      integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_const_mul]
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := a) (r := 1 - θ)
      ha (sub_pos.mpr hθ)
    have heq : (∫ x : ℝ in Ioi 0, x ^ (a - 1) * exp (x * (θ - 1))) =
        ∫ x : ℝ in Ioi 0, x ^ (a - 1) * exp (-((1 - θ) * x)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      ring_nf
    rw [heq, h]
    calc
      1 / Gamma a * ((1 / (1 - θ)) ^ a * Gamma a) = (1 / (1 - θ)) ^ a := by
        field_simp [Gamma_pos_of_pos ha]
      _ = ((1 - θ) ^ a)⁻¹ := by
        rw [one_div, Real.inv_rpow (sub_pos.mpr hθ).le]
      _ = (1 - θ) ^ (-a) := (Real.rpow_neg (sub_pos.mpr hθ).le a).symm
  · exact .of_forall fun _ => ENNReal.ofReal_lt_top

private lemma gamma_chernoff_factor (N : ℕ) (x : ℝ) (hx : 0 < x) :
    exp (-(1 - 1 / x) * ((N : ℝ) * x)) *
        (1 - (1 - 1 / x)) ^ (-(N : ℝ)) =
      exp (-(N : ℝ) * (x - 1 - log x)) := by
  have hθ : 1 - (1 - 1 / x) = x⁻¹ := by
    field_simp
    ring
  have hpow : (1 - (1 - 1 / x)) ^ (-(N : ℝ)) = exp ((N : ℝ) * log x) := by
    rw [hθ, ← Real.rpow_neg_one x, ← Real.rpow_mul hx.le,
      Real.rpow_def_of_pos hx]
    congr 1
    ring
  rw [hpow, ← Real.exp_add]
  congr 1
  field_simp
  ring

private lemma gammaRate_upper {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    (x - 1) ^ 2 / 8 ≤ x - 1 - log x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hsqrt0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hsqrt1 : 1 ≤ √x := by
    have hs := Real.sq_sqrt hx0.le
    nlinarith
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
  rw [Real.log_sqrt hx0.le] at hlog
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hsx := Real.sqrt_le_sqrt hx2
  have hsqrt32 : √x ≤ 3 / 2 := by nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hden : (√x + 1) ^ 2 ≤ 8 := by nlinarith
  have hsquare : (x - 1) ^ 2 / 8 ≤ (√x - 1) ^ 2 := by
    have hfactor : x - 1 = (√x - 1) * (√x + 1) := by
      nlinarith [Real.sq_sqrt hx0.le]
    rw [hfactor]
    have hp := mul_le_mul_of_nonneg_left hden (sq_nonneg (√x - 1))
    nlinarith
  nlinarith [Real.sq_sqrt hx0.le]

private lemma gammaRate_lower {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (x - 1) ^ 2 / 2 ≤ x - 1 - log x := by
  let d := 1 - x
  have hd : 0 < d := sub_pos.mpr hx1
  have hden : 0 < 1 + x := by linarith
  have hz : 0 ≤ d / x := div_nonneg hd.le hx0.le
  have hlog := Real.le_log_one_add_of_nonneg hz
  have hlog' : 2 * d / (1 + x) ≤ -log x := by
    calc
      2 * d / (1 + x) = 2 * (d / x) / (d / x + 2) := by
        field_simp
        dsimp only [d]
        ring
      _ ≤ log (1 + d / x) := hlog
      _ = -log x := by
        rw [← Real.log_inv]
        congr 1
        dsimp only [d]
        field_simp
        ring
  have hmul : 2 * d ≤ (-log x) * (1 + x) := (div_le_iff₀ hden).mp hlog'
  have hfirst : d ^ 2 / (1 + x) ≤ x - 1 - log x := by
    apply (div_le_iff₀ hden).mpr
    dsimp only [d] at hmul ⊢
    nlinarith
  calc
    (x - 1) ^ 2 / 2 = d ^ 2 / 2 := by dsimp only [d]; ring
    _ ≤ d ^ 2 / (1 + x) := by
      exact div_le_div_of_nonneg_left (sq_nonneg d) hden (by linarith)
    _ ≤ x - 1 - log x := hfirst

/-- Lemma 4.2 (i): optimized Chernoff bounds for the normalized Gamma renewal time. -/
theorem lemma4_2_i_proof (N : ℕ) (hN : 1 ≤ N) :
    (∀ x : ℝ, 1 ≤ x → (tauLaw N).real {y | x ≤ y / N} ≤
        Real.exp (-N * (x - 1 - Real.log x))) ∧
      ∀ x : ℝ, 0 < x → x < 1 →
        (tauLaw N).real {y | y / N ≤ x} ≤
          Real.exp (-N * (x - 1 - Real.log x)) := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have ha : 0 < (N : ℝ) := hN0
  let _ : IsProbabilityMeasure (tauLaw N) := isProbabilityMeasure_gammaMeasure ha one_pos
  have hmgf (θ : ℝ) (hθ : θ < 1) : mgf id (tauLaw N) θ = (1 - θ) ^ (-(N : ℝ)) := by
    simpa only [mgf, id_eq, tauLaw] using integral_exp_gammaMeasure ha hθ
  constructor
  · intro x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hθ0 : 0 ≤ 1 - 1 / x := sub_nonneg.mpr ((div_le_one hx0).mpr hx)
    have hθ1 : 1 - 1 / x < 1 := sub_lt_self 1 (one_div_pos.mpr hx0)
    have hevent : {y : ℝ | x ≤ y / (N : ℝ)} = {y | (N : ℝ) * x ≤ y} := by
      ext y
      simp only [mem_ofPred_eq]
      constructor
      · intro h
        have h' := (le_div_iff₀ hN0).mp h
        nlinarith
      · intro h
        apply (le_div_iff₀ hN0).mpr
        nlinarith
    rw [hevent]
    have h := measure_ge_le_exp_mul_mgf (μ := tauLaw N) (X := id)
      (ε := (N : ℝ) * x) (t := 1 - 1 / x) hθ0
      (by simpa only [tauLaw, id_eq] using integrable_exp_gammaMeasure ha hθ1)
    rw [hmgf (1 - 1 / x) hθ1, gamma_chernoff_factor N x hx0] at h
    simpa only [id_eq, mul_comm ((N : ℝ) * x) (1 - 1 / x)] using h
  · intro x hx0 hx1
    have hθ0 : 1 - 1 / x ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hx0]
      simpa using hx1.le
    have hθ1 : 1 - 1 / x < 1 := sub_lt_self 1 (one_div_pos.mpr hx0)
    have hevent : {y : ℝ | y / (N : ℝ) ≤ x} = {y | y ≤ (N : ℝ) * x} := by
      ext y
      simp only [mem_ofPred_eq]
      constructor
      · intro h
        have h' := (div_le_iff₀ hN0).mp h
        nlinarith
      · intro h
        apply (div_le_iff₀ hN0).mpr
        nlinarith
    rw [hevent]
    have h := measure_le_le_exp_mul_mgf (μ := tauLaw N) (X := id)
      (ε := (N : ℝ) * x) (t := 1 - 1 / x) hθ0
      (by simpa only [tauLaw, id_eq] using integrable_exp_gammaMeasure ha hθ1)
    rw [hmgf (1 - 1 / x) hθ1, gamma_chernoff_factor N x hx0] at h
    simpa only [id_eq, mul_comm ((N : ℝ) * x) (1 - 1 / x)] using h

private lemma gamma_deviation_subexp :
    ∃ c > 0, ∀ N : ℕ, 1 ≤ N →
      (tauLaw N).real {y | (N : ℝ) ^ (3 / 4 : ℝ) < |y - N|} ≤
        2 * exp (1 / 16) * exp (-c * (N : ℝ) ^ (1 / 2 : ℝ)) := by
  refine ⟨(1 / 16 : ℝ), by norm_num, fun N hN => ?_⟩
  have hNpos : 1 ≤ N := hN
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hNle : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let _ : IsProbabilityMeasure (tauLaw N) := isProbabilityMeasure_gammaMeasure hN0 one_pos
  by_cases hN1 : N = 1
  · subst N
    calc
      (tauLaw 1).real {y | ((1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) < |y - ((1 : ℕ) : ℝ)|} ≤ 1 :=
        measureReal_le_one
      _ ≤ 2 * exp (1 / 16) * exp (-(1 / 16) * (((1 : ℕ) : ℝ) ^ (1 / 2 : ℝ))) := by
        norm_num only [Nat.cast_one, one_rpow]
        have he : exp (1 / 16 : ℝ) * exp (-(1 / 16 : ℝ)) = 1 := by
          rw [← Real.exp_add]
          norm_num
        rw [mul_assoc, he, mul_one]
        norm_num
  · have hN2 : 2 ≤ N := by omega
    have hNg : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    let d : ℝ := (N : ℝ) ^ (-1 / 4 : ℝ)
    have hd0 : 0 < d := Real.rpow_pos_of_pos hN0 _
    have hdle : d ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNle (by norm_num)
    have hdlt : d < 1 := Real.rpow_lt_one_of_one_lt_of_neg hNg (by norm_num)
    have hNd : (N : ℝ) * d = (N : ℝ) ^ (3 / 4 : ℝ) := by
      calc
        (N : ℝ) * d = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-1 / 4 : ℝ) := by
          rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((1 : ℝ) + (-1 / 4 : ℝ)) := (Real.rpow_add hN0 _ _).symm
        _ = (N : ℝ) ^ (3 / 4 : ℝ) := by congr 1; ring
    have hNdsq : (N : ℝ) * d ^ 2 = (N : ℝ) ^ (1 / 2 : ℝ) := by
      calc
        (N : ℝ) * d ^ 2 = ((N : ℝ) * d) * d := by ring
        _ = (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (-1 / 4 : ℝ) := by rw [hNd]
        _ = (N : ℝ) ^ ((3 / 4 : ℝ) + (-1 / 4 : ℝ)) := (Real.rpow_add hN0 _ _).symm
        _ = (N : ℝ) ^ (1 / 2 : ℝ) := by congr 1; ring
    have hu : (tauLaw N).real {y | 1 + d ≤ y / (N : ℝ)} ≤
        exp (-(1 / 8) * (N : ℝ) ^ (1 / 2 : ℝ)) := by
      have ht := (lemma4_2_i_proof N hNpos).1 (1 + d) (by linarith)
      refine ht.trans (Real.exp_le_exp.mpr ?_)
      have hr := gammaRate_upper (x := 1 + d) (by linarith) (by linarith)
      have hm := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg N)
      dsimp only [d] at hNdsq ⊢
      dsimp only [d] at hm hNdsq
      nlinarith
    have hl : (tauLaw N).real {y | y / (N : ℝ) ≤ 1 - d} ≤
        exp (-(1 / 8) * (N : ℝ) ^ (1 / 2 : ℝ)) := by
      have ht := (lemma4_2_i_proof N hNpos).2 (1 - d) (by linarith) (by linarith)
      refine ht.trans (Real.exp_le_exp.mpr ?_)
      have hr := gammaRate_lower (x := 1 - d) (by linarith) (by linarith)
      have hr8 : (1 - d - 1) ^ 2 / 8 ≤ 1 - d - 1 - log (1 - d) := by
        have hs : 0 ≤ (1 - d - 1) ^ 2 := sq_nonneg _
        linarith
      have hm := mul_le_mul_of_nonneg_left hr8 (Nat.cast_nonneg N)
      nlinarith [hNdsq]
    have hsub : {y : ℝ | (N : ℝ) ^ (3 / 4 : ℝ) < |y - (N : ℝ)|} ⊆
        {y | 1 + d ≤ y / (N : ℝ)} ∪ {y | y / (N : ℝ) ≤ 1 - d} := by
      intro y hy
      change (N : ℝ) ^ (3 / 4 : ℝ) < |y - (N : ℝ)| at hy
      rw [lt_abs] at hy
      rcases hy with hy | hy
      · left
        change 1 + d ≤ y / (N : ℝ)
        apply (le_div_iff₀ hN0).mpr
        nlinarith [hNd]
      · right
        change y / (N : ℝ) ≤ 1 - d
        apply (div_le_iff₀ hN0).mpr
        nlinarith [hNd]
    calc
      (tauLaw N).real {y | (N : ℝ) ^ (3 / 4 : ℝ) < |y - N|} ≤
          (tauLaw N).real ({y | 1 + d ≤ y / (N : ℝ)} ∪ {y | y / (N : ℝ) ≤ 1 - d}) :=
        measureReal_mono hsub
      _ ≤ (tauLaw N).real {y | 1 + d ≤ y / (N : ℝ)} +
          (tauLaw N).real {y | y / (N : ℝ) ≤ 1 - d} := measureReal_union_le _ _
      _ ≤ 2 * exp (-(1 / 8) * (N : ℝ) ^ (1 / 2 : ℝ)) := by linarith
      _ ≤ 2 * exp (-(1 / 16) * (N : ℝ) ^ (1 / 2 : ℝ)) := by
        have he : exp (-(1 / 8) * (N : ℝ) ^ (1 / 2 : ℝ)) ≤
            exp (-(1 / 16) * (N : ℝ) ^ (1 / 2 : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hp := Real.rpow_nonneg hN0.le (1 / 2 : ℝ)
          linarith
        linarith
      _ ≤ 2 * exp (1 / 16) * exp (-(1 / 16) * (N : ℝ) ^ (1 / 2 : ℝ)) := by
        have he : (1 : ℝ) ≤ exp (1 / 16) := Real.one_le_exp (by norm_num)
        have hp : 0 ≤ exp (-(1 / 16) * (N : ℝ) ^ (1 / 2 : ℝ)) := (Real.exp_pos _).le
        nlinarith

private lemma poisson_exp_moment (s : ℝ≥0) (q : ℝ) :
    Integrable (fun n : ℕ => exp (q * n)) (poissonMeasure s) ∧
      ∫ n : ℕ, exp (q * n) ∂poissonMeasure s = exp ((s : ℝ) * (exp q - 1)) := by
  let a : ℝ≥0 := s * ⟨exp q, (exp_pos _).le⟩
  let b := exp ((s : ℝ) * (exp q - 1))
  have hs : HasSum (fun n : ℕ => exp (-(s : ℝ)) * (s : ℝ) ^ n / n.factorial * exp (q * n)) b := by
    have h := (hasSum_one_poissonMeasure a).mul_left b
    rw [mul_one] at h
    convert h using 1
    funext n
    have ha : (a : ℝ) = (s : ℝ) * exp q := rfl
    rw [mul_comm q, Real.exp_nat_mul, ha, mul_pow]
    dsimp only [b]
    rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add,
      show (s : ℝ) * (exp q - 1) + -((s : ℝ) * exp q) = -(s : ℝ) by ring]
    ring
  have hi : Integrable (fun n : ℕ => exp (q * n)) (poissonMeasure s) := by
    rw [integrable_poissonMeasure_iff]
    simpa only [Real.norm_eq_abs, Real.abs_exp] using hs.summable
  exact ⟨hi, (hasSum_integral_poissonMeasure hi).unique hs⟩

private lemma poisson_chernoff_factor (i d : ℝ) (hd : -1 < d) :
    exp (-(-log (1 + d)) * i) *
        exp ((1 + d) * i * (exp (-log (1 + d)) - 1)) =
      exp (-i * ((1 + d) - 1 - log (1 + d))) := by
  rw [Real.exp_neg, Real.exp_log (by linarith : 0 < 1 + d), ← Real.exp_add]
  congr 1
  field_simp [(by linarith : 1 + d ≠ 0)]
  ring

/-- Lemma 4.2 (iii): a Chernoff estimate for the lower tail of a Poisson variable. -/
theorem lemma4_2_iii_proof (η : ℝ) (hη : 0 < η) :
    ∃ C > 0, ∀ i N : ℕ, 1 ≤ i → 1 ≤ N →
      (poissonMeasure (Real.toNNReal ((1 + (N : ℝ) ^ (-η)) * i))).real {m | m < i} ≤
        exp (-C * i * (N : ℝ) ^ (-2 * η)) := by
  refine ⟨1 / 8, by norm_num, fun i N hi hN => ?_⟩
  have hi0 : 0 < (i : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hNle : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let d : ℝ := (N : ℝ) ^ (-η)
  have hd0 : 0 < d := Real.rpow_pos_of_pos hN0 _
  have hdle : d ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNle (by linarith)
  have hmgf : mgf (fun m : ℕ => (m : ℝ))
      (poissonMeasure (Real.toNNReal ((1 + d) * i))) (-log (1 + d)) =
        exp ((1 + d) * i * (exp (-log (1 + d)) - 1)) := by
    obtain ⟨_, h⟩ := poisson_exp_moment (Real.toNNReal ((1 + d) * i)) (-log (1 + d))
    rw [mgf]
    simpa only [Real.coe_toNNReal _ (by positivity : 0 ≤ (1 + d) * (i : ℝ))] using h
  have hsub : {m : ℕ | m < i} ⊆ {m | (m : ℝ) ≤ (i : ℝ)} := by
    intro m hm
    exact_mod_cast Nat.le_of_lt hm
  have ht := measure_le_le_exp_mul_mgf
    (μ := poissonMeasure (Real.toNNReal ((1 + d) * i))) (X := fun m : ℕ => (m : ℝ))
    (ε := (i : ℝ)) (t := -log (1 + d)) (by
      rw [neg_nonpos]
      exact Real.log_nonneg (by linarith))
    (by
      obtain ⟨hint, _⟩ := poisson_exp_moment (Real.toNNReal ((1 + d) * i)) (-log (1 + d))
      exact hint)
  rw [hmgf, poisson_chernoff_factor (i : ℝ) d (by linarith)] at ht
  have hmain := (measureReal_mono (μ := poissonMeasure (Real.toNNReal ((1 + d) * i))) hsub).trans ht
  refine hmain.trans (Real.exp_le_exp.mpr ?_)
  have hr := gammaRate_upper (x := 1 + d) (by linarith) (by linarith)
  have hm := mul_le_mul_of_nonneg_left hr hi0.le
  have hdsq : d ^ 2 = (N : ℝ) ^ (-2 * η) := by
    calc
      d ^ 2 = d ^ (2 : ℝ) := (Real.rpow_natCast d 2).symm
      _ = (N : ℝ) ^ ((-η) * (2 : ℝ)) := by
        rw [← Real.rpow_mul hN0.le]
      _ = (N : ℝ) ^ (-2 * η) := by congr 1; ring
  dsimp only [d] at hdsq ⊢
  nlinarith

private lemma ae_gamma_pos {a : ℝ} (ha : 0 < a) : ∀ᵐ x ∂gammaMeasure a 1, 0 < x := by
  let _ := isProbabilityMeasure_gammaMeasure ha one_pos
  have h := ofReal_cdf (gammaMeasure a 1) 0
  rw [cdf_gammaMeasure_eq_integral ha one_pos, integral_Iic_eq_integral_Iio] at h
  have hzero : (∫ x : ℝ in Iio 0, gammaPDFReal a 1 x) = 0 := by
    calc
      (∫ x : ℝ in Iio 0, gammaPDFReal a 1 x) = ∫ _x : ℝ in Iio 0, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Iio
        intro x hx
        simp [gammaPDFReal, not_le.mpr hx]
      _ = 0 := integral_zero _ _
  rw [hzero] at h
  have hnull : gammaMeasure a 1 (Iic 0) = 0 := by simpa using h.symm
  change Ioi 0 ∈ ae (gammaMeasure a 1)
  rw [mem_ae_iff, compl_Ioi]
  exact hnull

private lemma prod_real_eq_integral_exp_sections (N : ℕ) (hN : 0 < (N : ℝ))
    (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
    ((tauLaw N).prod (expMeasure 1)).real A =
      ∫ x, (expMeasure 1).real ((Prod.mk x) ⁻¹' A) ∂tauLaw N := by
  let _ : IsProbabilityMeasure (tauLaw N) := isProbabilityMeasure_gammaMeasure hN one_pos
  let _ := isProbabilityMeasure_expMeasure one_pos
  rw [← integral_indicator_one hA]
  change (∫ z, A.indicator (fun _ => (1 : ℝ)) z ∂(tauLaw N).prod (expMeasure 1)) = _
  rw [integral_prod _ ((integrable_const 1).indicator hA)]
  congr 1
  funext x
  exact integral_indicator_one (hA.preimage (by fun_prop))

private lemma exp_section_real {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    (expMeasure 1).real {y | x ≤ a * y} = exp (-x / a) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  have hb : 0 ≤ x / a := div_nonneg hx ha.le
  have hset : {y : ℝ | x ≤ a * y} = Ici (x / a) := by
    ext y
    change (x ≤ a * y) ↔ (x / a ≤ y)
    constructor
    · intro h
      apply (div_le_iff₀ ha).mpr
      nlinarith
    · intro h
      have h' := (div_le_iff₀ ha).mp h
      nlinarith
  have hdecomp : Ici (x / a) = Ioi (x / a) ∪ {x / a} := by
    ext y
    simp only [mem_Ici, mem_union, mem_Ioi, mem_singleton_iff]
    constructor
    · intro h
      rcases h.eq_or_lt with h | h
      · exact Or.inr h.symm
      · exact Or.inl h
    · rintro (h | h)
      · exact h.le
      · exact h.ge
  rw [hset, hdecomp, measureReal_union (μ := expMeasure 1) _ _
    (measure_ne_top _ _) (measure_ne_top _ _)]
  · rw [Exp.expMeasure_real_Ioi one_pos hb]
    simp [measureReal_def, Exp.expMeasure_singleton]
    ring
  · apply Set.disjoint_left.mpr
    intro y hy hys
    rw [mem_singleton_iff] at hys
    subst y
    exact lt_irrefl _ hy
  · exact measurableSet_singleton _

/-- Lemma 4.2 (iv): the negative-MGF formula for a Gamma time against an exponential time. -/
theorem lemma4_2_iv_proof (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      ((tauLaw N).prod (expMeasure 1)).real {z | z.1 ≤ (N : ℝ) ^ η * z.2} ≤
        exp (-C * (N : ℝ) ^ (1 - η)) := by
  refine ⟨1 / 2, by norm_num, fun N hN => ?_⟩
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hNle : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let a : ℝ := (N : ℝ) ^ η
  have ha : 0 < a := Real.rpow_pos_of_pos hN0 _
  have ha1 : 1 ≤ a := Real.one_le_rpow hNle hη0.le
  let _ : IsProbabilityMeasure (tauLaw N) := isProbabilityMeasure_gammaMeasure hN0 one_pos
  let _ := isProbabilityMeasure_expMeasure one_pos
  have hA : MeasurableSet {z : ℝ × ℝ | z.1 ≤ a * z.2} := by measurability
  rw [show {z : ℝ × ℝ | z.1 ≤ (N : ℝ) ^ η * z.2} = {z | z.1 ≤ a * z.2} from rfl,
    prod_real_eq_integral_exp_sections N hN0 _ hA]
  have hprod : (∫ x, (expMeasure 1).real ((Prod.mk x) ⁻¹' {z : ℝ × ℝ | z.1 ≤ a * z.2})
      ∂tauLaw N) = ∫ x, exp ((-1 / a) * x) ∂tauLaw N := by
    apply integral_congr_ae
    filter_upwards [ae_gamma_pos hN0] with x hx
    change (expMeasure 1).real {y | x ≤ a * y} = exp ((-1 / a) * x)
    rw [exp_section_real ha hx.le]
    congr 1
    ring
  rw [hprod]
  have hmgf : (∫ x, exp ((-1 / a) * x) ∂tauLaw N) = (1 + 1 / a) ^ (-(N : ℝ)) := by
    simpa only [tauLaw, neg_div, one_mul, sub_neg_eq_add] using
      (integral_exp_gammaMeasure hN0 (θ := -1 / a) (by
        have hp : 0 < 1 / a := one_div_pos.mpr ha
        simpa only [neg_div] using (neg_lt_zero.mpr hp).trans zero_lt_one))
  rw [hmgf, Real.rpow_def_of_pos (by positivity : 0 < 1 + 1 / a)]
  apply Real.exp_le_exp.mpr
  have hlog : 1 / (2 * a) ≤ log (1 + 1 / a) := by
    have h := Real.le_log_one_add_of_nonneg (x := 1 / a) (by positivity)
    have hq : 1 / (2 * a) ≤ 2 * (1 / a) / (1 / a + 2) := by
      field_simp
      nlinarith
    exact hq.trans h
  have hm := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr hN0.le)
  have hNdiv : (N : ℝ) / a = (N : ℝ) ^ (1 - η) := by
    calc
      (N : ℝ) / a = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-η) := by
        dsimp only [a]
        rw [div_eq_mul_inv, ← Real.rpow_neg hN0.le, Real.rpow_one]
      _ = (N : ℝ) ^ ((1 : ℝ) + (-η)) := (Real.rpow_add hN0 _ _).symm
      _ = (N : ℝ) ^ (1 - η) := by congr 1
  calc
    log (1 + 1 / a) * -(N : ℝ) ≤ 1 / (2 * a) * -(N : ℝ) := by nlinarith
    _ = -(1 / 2) * ((N : ℝ) / a) := by ring
    _ = -(1 / 2) * (N : ℝ) ^ (1 - η) := by rw [hNdiv]

/-- Lemma 4.2 (v): a uniform bound for shifted moments of a Poisson variable. -/
theorem lemma4_2_v_proof (r : ℝ) (hr : 1 ≤ r) :
    ∃ c > 0, ∀ s : ℝ≥0,
      Integrable (fun m : ℕ => (1 + (m : ℝ)) ^ r) (poissonMeasure s) ∧
        ∫ m, (1 + (m : ℝ)) ^ r ∂poissonMeasure s ≤ c * (1 + (s : ℝ) ^ r) := by
  exact Renewal.poissonMeasure_shifted_moment r (by linarith)


/-- Lemma 4.2 (ii): `P(|τ_N - N| > N^{3/4}) = oe(N)`, with `ε = 1/2`. -/
theorem lemma4_2_ii_proof :
    IsOe fun N => (tauLaw N).real {y | (N : ℝ) ^ (3 / 4 : ℝ) < |y - N|} := by
  obtain ⟨c, hc, h⟩ := gamma_deviation_subexp
  exact ⟨1 / 2, by norm_num, c, hc, 2 * exp (1 / 16), by positivity, h⟩

end ChaseEscape.Est
