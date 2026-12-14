module

public import ChaseEscape.Thm.T3
public import ChaseEscape.Calc.GammaMoments
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import ChaseEscape.Est.YStar
import ChaseEscape.Prob.LawLpTransfer
import ChaseEscape.Prob.TailMoment
import Mathlib.Algebra.Order.Floor.Semiring

/-! The recovered population in Theorem 6 (ii) and (iii). -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics

namespace ChaseEscape.Thm

private noncomputable def scaledRecovered (lam : ℝ) (scale : ℕ → ℝ)
    (N : ℕ) (ω : Cp.Space) : ℝ :=
  (Ex.recovered lam N ω : ℝ) / scale N

private theorem measurable_scaledRecovered (lam : ℝ) (scale : ℕ → ℝ) (N : ℕ) :
    Measurable (scaledRecovered lam scale N) :=
  (((measurable_of_countable (fun x : State => (R x : ℝ))).comp
    (K1.measurable_mergeFinal lam N)).comp (Cp.measurable_toClock lam)).div_const _

private theorem map_scaledRecovered {lam : ℝ} (h0 : 0 < lam) (scale : ℕ → ℝ) (N : ℕ) :
    Cp.commonMeasure.map (scaledRecovered lam scale N) =
      (lawOf lam N (fun x => (R x : ℝ) / scale N) : Measure ℝ) := by
  let f : State → ℝ := fun x => (R x : ℝ) / scale N
  let M := mergeFinal lam N ∘ Cp.toClock lam
  have hf : Measurable f := measurable_of_countable _
  change Cp.commonMeasure.map (f ∘ M) = ((finalLaw lam N).map f : Measure ℝ)
  rw [← Measure.map_map hf ((K1.measurable_mergeFinal lam N).comp
    (Cp.measurable_toClock lam)), Cp.map_mergeFinal h0 N, ProbabilityMeasure.toMeasure_map]
  rfl

private theorem scaledRecovered_tail {lam : ℝ} (h0 : 0 < lam) (N : ℕ)
    (x : ℝ) (hx : 1 ≤ x) :
    Cp.commonMeasure.real {ω | x < scaledRecovered lam (Ex.uN lam) N ω} ≤
      (Real.Gamma (1 + lam) * (2 : ℝ) ^ lam) * x ^ (-lam) := by
  cases N with
  | zero =>
    have hscale : Ex.uN lam 0 = 0 := by
      simpa only [Ex.uN, Nat.cast_zero] using Real.zero_rpow (one_div_pos.mpr h0).ne'
    simp only [scaledRecovered, hscale, div_zero, not_lt_of_ge (zero_le_one.trans hx),
      Set.ofPred_false, measureReal_empty]
    exact mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (by positivity)) (Real.rpow_nonneg (zero_le_one.trans hx) _)
  | succ n =>
    let N := n + 1
    have hN : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hscale : 1 ≤ Ex.uN lam N :=
      Real.one_le_rpow hN (one_div_pos.mpr h0).le
    have hs : 0 < Ex.uN lam N := zero_lt_one.trans_le hscale
    let t := x * Ex.uN lam N
    have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le hx hscale
    let k := ⌊t⌋₊
    have hk : 1 ≤ k := (Nat.one_le_floor_iff t).2 ht
    have hk_le : (k : ℝ) ≤ t := Nat.floor_le (zero_le_one.trans ht)
    have hk_ge : t / 2 ≤ (k : ℝ) := by
      have hkt := Nat.lt_floor_add_one t
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      change t < (k : ℝ) + 1 at hkt
      linarith
    have hmeas : MeasurableSet {ω : ClockSpace | t < (R (mergeFinal lam N ω) : ℝ)} :=
      (measurableSet_Ioi (a := t)).preimage
        ((measurable_of_countable (fun s : State => (R s : ℝ))).comp
          (K1.measurable_mergeFinal lam N))
    have hpull : {ω | x < scaledRecovered lam (Ex.uN lam) N ω} =
        Cp.toClock lam ⁻¹' {ω : ClockSpace | t < (R (mergeFinal lam N ω) : ℝ)} := by
      ext ω
      exact lt_div_iff₀ hs
    change Cp.commonMeasure.real {ω | x < scaledRecovered lam (Ex.uN lam) N ω} ≤ _
    rw [hpull, Measure.real, Cp.measure_clockEvent h0 hmeas]
    change clockMeasure.real {ω | t < (R (mergeFinal lam N ω) : ℝ)} ≤ _
    calc
      _ ≤ clockMeasure.real {ω | k < rProc (sigma lam N N ω) ω} := by
        apply ENNReal.toReal_mono (measure_ne_top _ _)
        apply measure_mono_ae
        filter_upwards [Clocks.proposition1_2_iv_proof lam h0 N (by omega)] with ω hω h
        have hcast : (k : ℝ) < (R (mergeFinal lam N ω) : ℝ) := hk_le.trans_lt h
        exact (Nat.cast_lt.mp hcast).trans_le hω
      _ ≤ Real.Gamma (1 + lam) * N * (k : ℝ) ^ (-lam) :=
        Est.YStar.measureReal_count_gt_le lam h0 N hk
      _ ≤ Real.Gamma (1 + lam) * N * (t / 2) ^ (-lam) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith) hk_ge (neg_nonpos.mpr h0.le))
          (mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Nat.cast_nonneg _))
      _ = _ := by
        have hpow : (Ex.uN lam N) ^ (-lam) = (N : ℝ)⁻¹ := by
          unfold Ex.uN
          rw [← Real.rpow_mul (Nat.cast_nonneg N), show 1 / lam * -lam = -1 by
            field_simp, Real.rpow_neg_one]
        rw [show t / 2 = x * Ex.uN lam N * (2 : ℝ)⁻¹ by simp [t, div_eq_mul_inv],
          Real.mul_rpow (by positivity : 0 ≤ x * Ex.uN lam N) (by norm_num),
          Real.mul_rpow (zero_le_one.trans hx) hs.le, hpow,
          ← Real.rpow_neg_eq_inv_rpow, neg_neg]
        have hN0 : (N : ℝ) ≠ 0 := (zero_lt_one.trans_le hN).ne'
        field_simp

private theorem mean_equivalent_of_convInLp_one {lam c : ℝ} {μ : ProbabilityMeasure ℝ}
    {scale : ℕ → ℝ} (hs : ∀ N, 0 ≤ scale N)
    (hs' : ∀ᶠ N in atTop, scale N ≠ 0) (hc : c ≠ 0)
    (hm : ∫ x, |x| ∂(μ : Measure ℝ) = c)
    (h : ConvInLp 1 (fun N => lawOf lam N (fun x => (R x : ℝ) / scale N)) μ) :
    (fun N => expect lam N (fun x => (R x : ℝ))) ~[atTop] fun N => c * scale N := by
  apply (isEquivalent_iff_tendsto_one (hs'.mono fun N hN => mul_ne_zero hc hN)).2
  have ht := h.2.2.2
  simp only [Real.rpow_one, hm] at ht
  have ht' := ht.div_const c
  rw [div_self hc] at ht'
  refine ht'.congr (fun N => ?_)
  dsimp only [Pi.div_apply]
  have hi :
      (∫ x, |x| ∂(lawOf lam N (fun x => (R x : ℝ) / scale N) : Measure ℝ)) =
        expect lam N (fun x => (R x : ℝ)) / scale N := by
    unfold lawOf expect
    rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_of_countable _).aemeasurable
      continuous_abs.aestronglyMeasurable, ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (hs N)))
  rw [hi, div_div, mul_comm]

/-- At criticality the recovered proportion converges in every order `p ≥ 1`. -/
theorem theorem6_ii_lp_proof (p : ℝ) (hp : 1 ≤ p) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) = recoveredCriticalMeasure ∧
      ConvInLp p (fun N => lawOf 1 N fun x => (R x : ℝ) / N) μ := by
  refine ⟨Identify.recoveredCriticalProbabilityMeasure, rfl, ?_⟩
  let scale : ℕ → ℝ := Nat.cast
  let Y := scaledRecovered 1 scale
  let r := p + 1
  have hr : 0 < r := by dsimp [r]; linarith
  have hY (N : ℕ) : Measurable (Y N) := measurable_scaledRecovered 1 scale N
  have hbound (N : ℕ) (ω : Cp.Space) : ‖|Y N ω| ^ r‖ ≤ (3 : ℝ) ^ r := by
    have hY0 : 0 ≤ Y N ω := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg hY0]
    apply Real.rpow_le_rpow hY0 _ hr.le
    cases N with
    | zero => simp [Y, scaledRecovered, scale]
    | succ n =>
      have hR : Ex.recovered 1 (n + 1) ω ≤ n + 1 + 2 := by
        have hpop := Ex.population 1 (n + 1) ω
        omega
      have hcast : (Ex.recovered 1 (n + 1) ω : ℝ) ≤ (n : ℝ) + 1 + 2 := by
        exact_mod_cast hR
      change (Ex.recovered 1 (n + 1) ω : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 3
      rw [div_le_iff₀ (by positivity : 0 < ((n + 1 : ℕ) : ℝ)), Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hi (N : ℕ) : Integrable (fun ω => |Y N ω| ^ r) Cp.commonMeasure :=
    (integrable_const ((3 : ℝ) ^ r)).mono'
      (((continuous_abs.rpow_const (fun _ => Or.inr hr.le)).measurable).comp
        (hY N)).aestronglyMeasurable
      (Eventually.of_forall (hbound N))
  refine convInLp_of_tendsto_ae_of_limit_moment (zero_lt_one.trans_le hp)
    (lt_add_one p) (fun N => (hY N).aemeasurable) T3.hasLaw_critical.aemeasurable
    (map_scaledRecovered one_pos scale) T3.hasLaw_critical.map_eq hi ⟨(3 : ℝ) ^ r, ?_⟩
    (Identify.integrable_recoveredCriticalMeasure_rpow hr.le) Ex.ae_recovered_critical
  intro N
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
    (integral_mono_ae (hi N) (integrable_const ((3 : ℝ) ^ r))
      (Eventually.of_forall fun ω => (le_abs_self _).trans (hbound N ω)))

/-- At criticality the expected recovered population is asymptotic to `log 2` times the size. -/
theorem theorem6_ii_mean_proof :
    (fun N => expect 1 N fun x => (R x : ℝ)) ~[atTop] fun N => Real.log 2 * N := by
  obtain ⟨μ, hμ, h⟩ := theorem6_ii_lp_proof 1 le_rfl
  refine mean_equivalent_of_convInLp_one (scale := fun N => (N : ℝ)) (μ := μ)
    (fun N => Nat.cast_nonneg N) ?_ (Real.log_pos (by norm_num)).ne' ?_ h
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact_mod_cast hN.ne'
  · rw [hμ, ← Identify.integral_recoveredCriticalMeasure_id]
    exact integral_congr_ae (Identify.ae_recoveredCriticalMeasure_mem_Icc.mono fun x hx =>
      abs_of_nonneg hx.1)

/-- Above criticality the scaled recovery count converges in exactly the orders
`1 ≤ p < λ`. -/
theorem theorem6_iii_lp_proof (lam : ℝ) (h1 : 1 < lam) (p : ℝ) (hp : 1 ≤ p) :
    ConvInLp p (fun N => lawOf lam N fun x => (R x : ℝ) / (N : ℝ) ^ (1 / lam))
      (expOfPowExpLaw lam) ↔ p < lam := by
  have h0 := zero_lt_one.trans h1
  refine ⟨fun h => lt_of_not_ge fun hle =>
    GammaMoments.not_integrable_expOfPowExpLaw_rpow h0 hle h.2.2.1, ?_⟩
  intro hpl
  obtain ⟨r, hpr, hrl⟩ := exists_between hpl
  have hp0 := zero_lt_one.trans_le hp
  have hr := hp0.trans hpr
  let Y := scaledRecovered lam (Ex.uN lam)
  have hY (N : ℕ) : AEMeasurable (Y N) Cp.commonMeasure :=
    (measurable_scaledRecovered lam (Ex.uN lam) N).aemeasurable
  let K := Real.Gamma (1 + lam) * (2 : ℝ) ^ lam
  have hK : 0 ≤ K := mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
  have hm (N : ℕ) : Integrable (fun ω => |Y N ω| ^ r) Cp.commonMeasure ∧
      ∫ ω, |Y N ω| ^ r ∂Cp.commonMeasure ≤ TailMoment.momentConstant K lam r := by
    have hn (ω : Cp.Space) : 0 ≤ Y N ω :=
      div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have he : (fun ω => |Y N ω| ^ r) = fun ω => Y N ω ^ r := by
      funext ω
      rw [abs_of_nonneg (hn ω)]
    rw [he]
    exact TailMoment.integrable_and_integral_le Cp.commonMeasure (hY N)
      (Eventually.of_forall hn) hK hr hrl (scaledRecovered_tail h0 N)
  have hZ := T3.hasLaw_ratio lam
  exact convInLp_of_tendsto_ae_of_limit_moment hp0 hpr hY hZ.aemeasurable
    (map_scaledRecovered h0 (Ex.uN lam)) hZ.map_eq (fun N => (hm N).1)
    ⟨_, fun N => (hm N).2⟩ (GammaMoments.integrable_expOfPowExpLaw_rpow h0 (by linarith) hrl)
    (T3.ae_recovered_supercritical h1)

/-- Above criticality the expected recovered population has coefficient `Γ(1 - 1/λ)`. -/
theorem theorem6_iii_mean_proof (lam : ℝ) (h1 : 1 < lam) :
    (fun N => expect lam N fun x => (R x : ℝ)) ~[atTop]
      fun N => Real.Gamma (1 - 1 / lam) * (N : ℝ) ^ (1 / lam) := by
  have h0 := zero_lt_one.trans h1
  refine mean_equivalent_of_convInLp_one (scale := Ex.uN lam)
    (fun N => Real.rpow_nonneg (Nat.cast_nonneg N) _) ?_
    (Real.Gamma_pos_of_pos (sub_pos.mpr ((div_lt_one h0).2 h1))).ne'
    (GammaMoments.integral_expOfPowExpLaw_one h1)
    ((theorem6_iii_lp_proof lam h1 1 le_rfl).2 h1)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (Real.rpow_pos_of_pos (by exact_mod_cast hN) _).ne'

end ChaseEscape.Thm
