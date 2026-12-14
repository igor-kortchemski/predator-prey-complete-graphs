module

public import ChaseEscape.Thm.T4
public import ChaseEscape.Thm.T5Aux
public import ChaseEscape.Prob.LawLpTransfer
public import ChaseEscape.Prob.LawLpNeg
public import ChaseEscape.Calc.GammaMoments
import ChaseEscape.Chain.Observables

/-! Infected population at absorption in the critical and supercritical regimes. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Asymptotics

namespace ChaseEscape.Thm

open ChaseEscape

private noncomputable def coupledFinal (lam : ℝ) (N : ℕ) : Cp.Space → State :=
  mergeFinal lam N ∘ Cp.toClock lam

private theorem measurable_coupledFinal (lam : ℝ) (N : ℕ) :
    Measurable (coupledFinal lam N) :=
  (K1.measurable_mergeFinal lam N).comp (Cp.measurable_toClock lam)

private theorem coupledFinal_law {lam : ℝ} (h0 : 0 < lam) (N : ℕ) (f : State → ℝ) :
    Cp.commonMeasure.map (f ∘ coupledFinal lam N) = (lawOf lam N f : Measure ℝ) := by
  change Cp.commonMeasure.map (f ∘ mergeFinal lam N ∘ Cp.toClock lam) = _
  rw [← Measure.map_map (measurable_of_countable f)
    ((K1.measurable_mergeFinal lam N).comp (Cp.measurable_toClock lam)),
    Cp.map_mergeFinal h0 N]
  rfl

private theorem integral_lawOf (lam : ℝ) (N : ℕ) (f : State → ℝ) (g : ℝ → ℝ)
    (hg : AEStronglyMeasurable g (lawOf lam N f : Measure ℝ)) :
    (∫ x, g x ∂(lawOf lam N f : Measure ℝ)) = expect lam N (g ∘ f) := by
  change (∫ x, g x ∂Measure.map f (finalLaw lam N : Measure State)) = _
  rw [integral_map (measurable_of_countable f).aemeasurable hg]
  rfl

private theorem critical_ae_limit :
    ∀ᵐ ω ∂Cp.commonMeasure, Tendsto
      (fun N => (Ex.infected 1 N ω : ℝ) / N) atTop
      (𝓝 (1 - min 1 (Cp.X ω / Cp.B ω))) := by
  filter_upwards [Ex.ae_recovered_critical, Ex.ae_survivor_fraction_critical] with ω hr hs
  have hsmall : Tendsto (fun N : ℕ => 2 / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using T3.const_div_pow_tendsto zero_lt_one 2
  have ht := ((hsmall.const_add 1).sub hs).sub hr
  rw [add_zero, sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hp := congrArg (Nat.cast : ℕ → ℝ) (Ex.population 1 N ω)
  push_cast at hp
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  linarith

private theorem critical_bound (N : ℕ) (ω : Cp.Space) :
    |(Ex.infected 1 N ω : ℝ) / N| ≤ 3 := by
  have hp := Ex.population 1 N ω
  have hi : Ex.infected 1 N ω ≤ N + 2 := by omega
  have hi' : (Ex.infected 1 N ω : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast hi
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  by_cases hN : N = 0
  · simp [hN]
  · have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    rw [div_le_iff₀ hn]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    nlinarith

/-- Theorem 7 (ii): all positive moments converge in the critical regime. -/
theorem theorem7_ii_lp_proof (p : ℝ) (hp : 1 ≤ p) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) = infectedCriticalMeasure ∧
      ConvInLp p (fun N => lawOf 1 N fun x => (I x : ℝ) / N) μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let r := p + 1
  have hpr : p < r := by simp [r]
  let Y : ℕ → Cp.Space → ℝ := fun N ω => (Ex.infected 1 N ω : ℝ) / N
  let Z : Cp.Space → ℝ := fun ω => 1 - min 1 (Cp.X ω / Cp.B ω)
  have hL : HasLaw Z infectedCriticalMeasure Cp.commonMeasure := by
    have hm : AEMeasurable (fun x : ℝ => 1 - x) recoveredCriticalMeasure := by fun_prop
    rw [← Identify.recoveredCriticalMeasure_map_one_sub]
    exact (hasLaw_map hm).fun_comp T3.hasLaw_critical
  have hmeasY (N : ℕ) : AEMeasurable (Y N) Cp.commonMeasure := by
    exact (((measurable_of_countable fun x : State => (I x : ℝ) / N).comp
      (measurable_coupledFinal 1 N))).aemeasurable
  have hYr (N : ℕ) : Integrable (fun ω => |Y N ω| ^ r) Cp.commonMeasure := by
    apply Integrable.mono' (integrable_const (3 ^ r)) (by fun_prop)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (critical_bound N ω) (by dsimp [r]; linarith)
  refine ⟨Identify.infectedCriticalProbabilityMeasure, rfl, ?_⟩
  refine convInLp_of_tendsto_ae_of_limit_moment (Y := Y) (Z := Z) (r := r)
    hp0 hpr hmeasY hL.aemeasurable (fun N => ?_) hL.map_eq hYr ⟨3 ^ r, fun N => ?_⟩
    (Identify.integrable_infectedCriticalMeasure_rpow (by dsimp [r]; linarith)) ?_
  · simpa [Y, Ex.infected, coupledFinal, Function.comp_def] using
      coupledFinal_law one_pos N (fun x : State => (I x : ℝ) / N)
  · calc
      (∫ ω, |Y N ω| ^ r ∂Cp.commonMeasure) ≤ ∫ _ω, 3 ^ r ∂Cp.commonMeasure := by
        apply integral_mono (hYr N) (integrable_const _)
        intro ω
        exact Real.rpow_le_rpow (abs_nonneg _) (critical_bound N ω) (by dsimp [r]; linarith)
      _ = 3 ^ r := by simp
  · exact critical_ae_limit

/-- Theorem 7 (ii): the critical mean is asymptotic to `(1 - log 2) N`. -/
theorem theorem7_ii_mean_proof :
    (fun N => expect 1 N fun x => (I x : ℝ)) ~[atTop] fun N => (1 - Real.log 2) * N := by
  obtain ⟨μ, hμ, hLp⟩ := theorem7_ii_lp_proof 1 le_rfl
  have hInt (N : ℕ) :
      (∫ x, |x| ^ (1 : ℝ) ∂(lawOf 1 N (fun x : State => (I x : ℝ) / N) : Measure ℝ)) =
        (expect 1 N fun x : State => (I x : ℝ)) / N := by
    rw [integral_lawOf _ _ _ _ (by fun_prop)]
    simp only [Real.rpow_one]
    unfold expect
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [] with x
    exact abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hlimInt : (∫ x, |x| ^ (1 : ℝ) ∂(μ : Measure ℝ)) = 1 - Real.log 2 := by
    rw [hμ]
    simp only [Real.rpow_one]
    rw [← Identify.integral_infectedCriticalMeasure_id]
    apply integral_congr_ae
    filter_upwards [Identify.ae_infectedCriticalMeasure_mem_Icc] with x hx
    exact abs_of_nonneg hx.1
  have hmom := hLp.2.2.2
  rw [hlimInt] at hmom
  have hmean : Tendsto (fun N => (expect 1 N fun x : State => (I x : ℝ)) / N) atTop
      (𝓝 (1 - Real.log 2)) := by
    simpa only [hInt] using hmom
  have hc : 0 < 1 - Real.log 2 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    linarith
  have he : ∀ᶠ N : ℕ in atTop, (1 - Real.log 2) * (N : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact mul_ne_zero hc.ne' (by exact_mod_cast hN.ne')
  apply (Asymptotics.isEquivalent_iff_tendsto_one he).2
  have ht := hmean.div_const (1 - Real.log 2)
  rw [div_self hc.ne'] at ht
  apply ht.congr
  intro N
  simp only [Pi.div_apply, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Theorem 7 (iii) mean, with the parallel Theorem 6 and Theorem 5 results as inputs. -/
theorem theorem7_iii_mean_proof_of (lam : ℝ) (h1 : 1 < lam)
    (h6 : (fun N => expect lam N fun x => (R x : ℝ)) ~[atTop]
      fun N => Real.Gamma (1 - 1 / lam) * (N : ℝ) ^ (1 / lam))
    (h5 : Tendsto (fun N => expect lam N fun x => (S x : ℝ)) atTop (𝓝 (1 / lam))) :
    (fun N : ℕ => (N : ℝ) - (expect lam N fun x => (I x : ℝ)) -
        Real.Gamma (1 - 1 / lam) * (N : ℝ) ^ (1 / lam)) =o[atTop]
      fun N => (N : ℝ) ^ (1 / lam) := by
  have h0 : 0 < lam := zero_lt_one.trans h1
  have ha : 0 < 1 / lam := one_div_pos.mpr h0
  let u : ℕ → ℝ := fun N => (N : ℝ) ^ (1 / lam)
  have hG : Real.Gamma (1 - 1 / lam) ≠ 0 :=
    (Real.Gamma_pos_of_pos (sub_pos.mpr ((div_lt_one h0).2 h1))).ne'
  have hR := h6.isLittleO.const_mul_right (inv_ne_zero hG)
  simp only [← mul_assoc, inv_mul_cancel₀ hG, one_mul] at hR
  have hzero : Tendsto (fun N : ℕ =>
      ((expect lam N fun x : State => (S x : ℝ)) - 2) / u N) atTop (𝓝 0) := by
    have ht := (h5.sub_const 2).mul (T3.const_div_pow_tendsto ha 1)
    rw [mul_zero] at ht
    apply ht.congr
    intro N
    simp [u, div_eq_mul_inv]
  have hS : (fun N => (expect lam N fun x : State => (S x : ℝ)) - 2) =o[atTop] u := by
    apply (Asymptotics.isLittleO_iff_tendsto' ?_).2 hzero
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN hu
    exact (Real.rpow_pos_of_pos (by exact_mod_cast hN) _).ne' hu |>.elim
  apply (hR.add hS).congr_left
  intro N
  have ht := Chain.expect_total (lam := lam) (N := N)
  rw [Chain.expect_add, Chain.expect_add] at ht
  dsimp [u]
  linarith

end ChaseEscape.Thm
