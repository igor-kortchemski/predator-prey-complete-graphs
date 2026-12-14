module

public import ChaseEscape.Thm.T3
import Mathlib.MeasureTheory.Integral.Indicator

/-! The three limiting statements for the infected population. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ChaseEscape.Thm

/-- Theorem 4 (i), subcritical convergence of the infected population to zero in probability. -/
theorem theorem4_i_proof (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => prob lam N {x | ε ≤ |(I x : ℝ)|}) atTop (𝓝 0) := by
  let M := fun N => mergeFinal lam N ∘ Cp.toClock lam
  have hm (N : ℕ) : Measurable (M N) :=
    (K1.measurable_mergeFinal lam N).comp (Cp.measurable_toClock lam)
  let A : ℕ → Set Cp.Space := fun N => M N ⁻¹' {x | ε ≤ |(I x : ℝ)|}
  have heq (N : ℕ) : prob lam N {x | ε ≤ |(I x : ℝ)|} = Cp.commonMeasure.real (A N) := by
    rw [prob, show (finalLaw lam N : Measure State) = (final lam N).toMeasure from rfl,
      ← Cp.map_mergeFinal h0 N, map_measureReal_apply (hm N) MeasurableSet.of_discrete]
  simp_rw [heq]
  rw [← measureReal_empty (μ := Cp.commonMeasure)]
  apply (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
  · intro N
    exact MeasurableSet.of_discrete.preimage (hm N)
  · filter_upwards [Ex.ae_exit_subcritical h0 h1] with ω hω
    filter_upwards [hω] with N hN
    change (ε ≤ |(Ex.infected lam N ω : ℝ)|) ↔ False
    simpa [Ex.infected_eq_zero hN] using hε.not_ge

/-- Theorem 4 (ii), the critical infected law including the atom at zero. -/
theorem theorem4_ii_proof :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) = infectedCriticalMeasure ∧
      ConvInDist (fun N => lawOf 1 N fun x => (I x : ℝ) / N) μ := by
  refine ⟨Identify.infectedCriticalProbabilityMeasure, rfl, ?_⟩
  have hL : HasLaw (fun ω => 1 - min 1 (Cp.X ω / Cp.B ω))
      infectedCriticalMeasure Cp.commonMeasure := by
    have hm : AEMeasurable (fun x : ℝ => 1 - x) recoveredCriticalMeasure := by fun_prop
    rw [← Identify.recoveredCriticalMeasure_map_one_sub]
    exact (hasLaw_map hm).fun_comp T3.hasLaw_critical
  apply T3.convInDist_of_coupled one_pos hL
  filter_upwards [Ex.ae_recovered_critical, Ex.ae_survivor_fraction_critical] with ω hr hs
  have hsmall : Tendsto (fun N : ℕ => 2 / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using T3.const_div_pow_tendsto zero_lt_one 2
  have ht := ((hsmall.const_add 1).sub hs).sub hr
  rw [add_zero, sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  change 1 + 2 / (N : ℝ) - (Dn.survivor 1 N ω : ℝ) / N - (Ex.recovered 1 N ω : ℝ) / N =
    (Ex.infected 1 N ω : ℝ) / N
  have hp := congrArg (Nat.cast : ℕ → ℝ) (Ex.population 1 N ω)
  push_cast at hp
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  linarith

/-- Theorem 4 (iii), the supercritical limit law of the infected deficit. -/
theorem theorem4_iii_proof (lam : ℝ) (h1 : 1 < lam) :
    ConvInDist (fun N => lawOf lam N fun x => ((N : ℝ) - I x) / (N : ℝ) ^ (1 / lam))
      (expOfPowExpLaw lam) := by
  have h0 := zero_lt_one.trans h1
  apply T3.convInDist_of_coupled h0 (T3.hasLaw_ratio lam)
  filter_upwards [T3.ae_recovered_supercritical h1, Ex.ae_exit_supercritical h1] with ω hr he
  have ht := hr.sub (T3.const_div_pow_tendsto (one_div_pos.mpr h0) 2)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [he] with N he
  change (Ex.recovered lam N ω : ℝ) / Ex.uN lam N - 2 / Ex.uN lam N =
    ((N : ℝ) - Ex.infected lam N ω) / Ex.uN lam N
  have hp := Ex.population lam N ω
  rw [he, zero_add] at hp
  have hc := congrArg (Nat.cast : ℕ → ℝ) hp
  push_cast at hc
  rw [← sub_div]
  congr 1
  linarith

end ChaseEscape.Thm
