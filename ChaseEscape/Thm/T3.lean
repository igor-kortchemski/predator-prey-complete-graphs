module

public import ChaseEscape.Limit.Exit
public import ChaseEscape.Limit.Identify
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The three limiting laws of the recovered population. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace ChaseEscape.T3

/-- Weak convergence of coupled final-state observables gives weak convergence of their PMF laws. -/
theorem convInDist_of_coupled {lam : ℝ} (h0 : 0 < lam) {f : ℕ → State → ℝ}
    {Z : Cp.Space → ℝ} {μ : ProbabilityMeasure ℝ}
    (hZ : HasLaw Z (μ : Measure ℝ) Cp.commonMeasure)
    (ht : ∀ᵐ ω ∂Cp.commonMeasure, Tendsto
      (fun N => f N (mergeFinal lam N (Cp.toClock lam ω))) atTop (𝓝 (Z ω))) :
    ConvInDist (fun N => lawOf lam N (f N)) μ := by
  let M := fun N => mergeFinal lam N ∘ Cp.toClock lam
  have hm (N : ℕ) : Measurable (M N) :=
    (K1.measurable_mergeFinal lam N).comp (Cp.measurable_toClock lam)
  have hc := (tendstoInDistribution_of_ae_tendsto
    (fun N => ((measurable_of_countable (f N)).comp (hm N)).aemeasurable)
    hZ.aemeasurable ht).tendsto
  have htarget :
      ProbabilityMeasure.map (⟨Cp.commonMeasure, inferInstance⟩ : ProbabilityMeasure Cp.Space) Z = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    exact hZ.map_eq
  change Tendsto _ atTop (𝓝 (ProbabilityMeasure.map
    (⟨Cp.commonMeasure, inferInstance⟩ : ProbabilityMeasure Cp.Space) Z)) at hc
  rw [htarget] at hc
  refine hc.congr (fun N => ProbabilityMeasure.toMeasure_injective ?_)
  change Cp.commonMeasure.map (f N ∘ M N) = ((finalLaw lam N).map (f N) : Measure ℝ)
  rw [ProbabilityMeasure.toMeasure_map, ← Measure.map_map (measurable_of_countable (f N))
    (hm N), Cp.map_mergeFinal h0 N]
  rfl

/-- The initial pair in recovery-first order has the product law of two unit exponentials. -/
theorem hasLaw_initial : HasLaw (fun ω => (Cp.X ω, Cp.B ω))
    ((expMeasure 1).prod (expMeasure 1)) Cp.commonMeasure := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hm : Measurable (fun ω => (Cp.B ω, Cp.X ω)) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk
      ((measurable_pi_apply 0).comp measurable_snd)
  refine ⟨(measurable_swap.comp hm).aemeasurable, ?_⟩
  change Cp.commonMeasure.map (Prod.swap ∘ fun ω => (Cp.B ω, Cp.X ω)) = _
  rw [← Measure.map_map measurable_swap hm, Cp.map_initial, Measure.prod_swap]

/-- The limit of the supercritical recovery count has the exponential-mixture law of the statement. -/
theorem hasLaw_ratio (lam : ℝ) :
    HasLaw (fun ω => Cp.X ω / Cp.B ω ^ (1 / lam))
      (expOfPowExpLaw lam : Measure ℝ) Cp.commonMeasure := by
  have hm : AEMeasurable (fun z : ℝ × ℝ => z.1 / z.2 ^ (1 / lam))
      ((expMeasure 1).prod (expMeasure 1)) := by fun_prop
  exact (hasLaw_map hm).fun_comp hasLaw_initial

/-- The critical recovery limit has the law of the truncated exponential ratio. -/
theorem hasLaw_critical :
    HasLaw (fun ω => min 1 (Cp.X ω / Cp.B ω)) recoveredCriticalMeasure Cp.commonMeasure := by
  have hm : AEMeasurable (fun z : ℝ × ℝ => min 1 (z.1 / z.2))
      ((expMeasure 1).prod (expMeasure 1)) := by fun_prop
  rw [← Identify.expOne_prod_map_min_one_div]
  exact (hasLaw_map hm).fun_comp hasLaw_initial

/-- A fixed real numerator divided by a positive power of the population tends to zero. -/
theorem const_div_pow_tendsto {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (fun N : ℕ => c / (N : ℝ) ^ a) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
    (tendsto_inv_atTop_zero.comp h).const_mul c

/-- The recovered and unimpeded recovery counts eventually agree above criticality. -/
theorem ae_recovered_supercritical {lam : ℝ} (h1 : 1 < lam) :
    ∀ᵐ ω ∂Cp.commonMeasure,
      Tendsto (fun N => (Ex.recovered lam N ω : ℝ) / Ex.uN lam N) atTop
        (𝓝 (Cp.X ω / Cp.B ω ^ (1 / lam))) := by
  have h0 := zero_lt_one.trans h1
  filter_upwards [Ex.ae_exit_supercritical h1, Ex.ae_recovered_eq_YStar h0, Ex.ae_YStar_limit h0]
    with ω he hr ht
  apply ht.congr'
  filter_upwards [he, hr] with N he hr
  rw [hr he]

end ChaseEscape.T3

namespace ChaseEscape.Thm

/-- Theorem 3 (i), the subcritical limit law of the recovered deficit. -/
theorem theorem3_i_proof (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    ConvInDist (fun N => lawOf lam N fun x => ((N : ℝ) - R x) / (N : ℝ) ^ (1 - lam))
      (powExpLaw lam) := by
  have hX : HasLaw Cp.X (expOne : Measure ℝ) Cp.commonMeasure :=
    (Y3.hasLaw_kendallCoordinate 0).comp
      (measurePreserving_snd (μ := Y3.P) (ν := Y3.P)).hasLaw
  apply T3.convInDist_of_coupled h0 (Identify.hasLaw_rpow hX lam)
  filter_upwards [Ex.ae_exit_subcritical h0 h1, Dn.ae_survivor_subcritical h0 h1] with ω he hs
  have ht := hs.sub (T3.const_div_pow_tendsto (sub_pos.mpr h1) 2)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [he] with N he
  change (Dn.survivor lam N ω : ℝ) / Dn.dN lam N - 2 / Dn.dN lam N =
    ((N : ℝ) - Ex.recovered lam N ω) / Dn.dN lam N
  have hp := Ex.population lam N ω
  rw [Ex.infected_eq_zero he, add_zero] at hp
  have hc := congrArg (Nat.cast : ℕ → ℝ) hp
  push_cast at hc
  rw [← sub_div]
  congr 1
  linarith

/-- Theorem 3 (ii), the critical limit law of the recovered proportion. -/
theorem theorem3_ii_proof :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) = recoveredCriticalMeasure ∧
      ConvInDist (fun N => lawOf 1 N fun x => (R x : ℝ) / N) μ := by
  refine ⟨Identify.recoveredCriticalProbabilityMeasure, rfl, ?_⟩
  exact T3.convInDist_of_coupled one_pos T3.hasLaw_critical Ex.ae_recovered_critical

/-- Theorem 3 (iii), the supercritical limit law of the recovered population. -/
theorem theorem3_iii_proof (lam : ℝ) (h1 : 1 < lam) :
    ConvInDist (fun N => lawOf lam N fun x => (R x : ℝ) / (N : ℝ) ^ (1 / lam))
      (expOfPowExpLaw lam) := by
  exact T3.convInDist_of_coupled (zero_lt_one.trans h1) (T3.hasLaw_ratio lam)
    (T3.ae_recovered_supercritical h1)

end ChaseEscape.Thm
