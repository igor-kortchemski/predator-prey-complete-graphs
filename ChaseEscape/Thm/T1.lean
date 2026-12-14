module

public import ChaseEscape.Clocks
import ChaseEscape.Limit.CommonSpace
import ChaseEscape.Clocks.Prop12
import ChaseEscape.Clocks.Thm11
import ChaseEscape.Calc.Exp
import Mathlib.MeasureTheory.Integral.Indicator

/-! The three extinction limits of Theorem 1, conditional on Lemma 2.1. -/

public section

open Set Filter MeasureTheory ProbabilityTheory Topology
open ChaseEscape.K1 ChaseEscape.K2

namespace ChaseEscape.Thm

private def raceEvent (lam : ℝ) (N : ℕ) : Set ClockSpace :=
  {ω | sigma lam N N ω < rho N ω}

private theorem measurableSet_raceEvent (lam : ℝ) (N : ℕ) :
    MeasurableSet (raceEvent lam N) :=
  measurableSet_lt (measurable_sigma lam N N) (measurable_rho N)

private theorem prob_ext_eq_race_sub_crossing {lam : ℝ} (h0 : 0 < lam)
    {N : ℕ} (hN : 1 ≤ N) :
    prob lam N Eext = clockMeasure.real (raceEvent lam N) -
      clockMeasure.real {ω | sigma lam N N ω < rho N ω ∧
        ∃ t ∈ Icc 0 (sigma lam N N ω), sbar lam N t ω + 1 < rProc t ω} := by
  let E : Set ClockSpace := {ω | S (mergeFinal lam N ω) = 0}
  let Q := raceEvent lam N
  have hE : MeasurableSet E :=
    (MeasurableSet.of_discrete : MeasurableSet Eext).preimage (measurable_mergeFinal lam N)
  have hevent := Clocks.proposition1_2_i_event lam h0 N hN
  have hsub : ∀ᵐ ω ∂clockMeasure, ω ∈ E → ω ∈ Q := by
    filter_upwards [hevent, ae_good lam N] with ω he hω hmem
    have hg : ∀ t ∈ Icc 0 (sigma lam N N ω), rProc t ω ≤ sbar lam N t ω + 1 :=
      he ▸ hmem
    change sigma lam N N ω < rho N ω
    by_contra! hle
    have ht : 0 ≤ rho N ω := by
      rw [← rho_zero ω]
      exact (rho_strictMono hω.birth_pos).monotone (Nat.zero_le N)
    have hbirth := (le_birthCount_iff hω ht N).mpr le_rfl
    have hdeath : N ≤ sbar lam N (rho N ω) ω := by
      have := hg (rho N ω) ⟨ht, hle⟩
      omega
    exact hω.no_ties N N hN (le_antisymm ((le_sbar_iff h0 hω ht le_rfl).mp hdeath) hle)
  have heq : E ∩ Q =ᵐ[clockMeasure] E := by
    filter_upwards [hsub] with ω hω
    exact propext ⟨And.left, fun he => ⟨he, hω he⟩⟩
  have hcross : Q \ (E ∩ Q) =ᵐ[clockMeasure]
      {ω | sigma lam N N ω < rho N ω ∧
        ∃ t ∈ Icc 0 (sigma lam N N ω), sbar lam N t ω + 1 < rProc t ω} := by
    filter_upwards [hevent] with ω hω
    change (sigma lam N N ω < rho N ω ∧
      ¬ (S (mergeFinal lam N ω) = 0 ∧ sigma lam N N ω < rho N ω)) = _
    change (S (mergeFinal lam N ω) = 0) =
      (∀ t ∈ Icc 0 (sigma lam N N ω), rProc t ω ≤ sbar lam N t ω + 1) at hω
    rw [hω]
    apply propext
    constructor
    · rintro ⟨hq, hbad⟩
      have hviol : ¬ ∀ t ∈ Icc 0 (sigma lam N N ω), rProc t ω ≤ sbar lam N t ω + 1 :=
        fun hg => hbad ⟨hg, hq⟩
      push Not at hviol
      exact ⟨hq, hviol⟩
    · rintro ⟨hq, t, ht, hviol⟩
      refine ⟨hq, ?_⟩
      rintro ⟨hg, _⟩
      exact (not_le_of_gt hviol) (hg t ht)
  have hp := Clocks.proposition1_2_i_of_law lam h0 N hN
    (Clocks.mergeFinal_law_of_path_formula lam N (Clocks.theorem1_1_proof lam h0 N hN))
  rw [← measureReal_congr hcross,
    measureReal_sdiff inter_subset_right (hE.inter (measurableSet_raceEvent lam N)),
    measureReal_congr heq, measureReal_congr hevent, ← hp]
  ring

private theorem tendsto_prob_ext_of_race {lam p : ℝ} (h0 : 0 < lam)
    (h21 : Tendsto (fun N => clockMeasure.real {ω | sigma lam N N ω < rho N ω ∧
      ∃ t ∈ Icc 0 (sigma lam N N ω), sbar lam N t ω + 1 < rProc t ω}) atTop (𝓝 0))
    (hrace : Tendsto (fun N => clockMeasure.real (raceEvent lam N)) atTop (𝓝 p)) :
    Tendsto (fun N => prob lam N Eext) atTop (𝓝 p) := by
  rw [← sub_zero p]
  apply (hrace.sub h21).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact (prob_ext_eq_race_sub_crossing h0 hN).symm

private theorem tendsto_race_of_eventually {lam : ℝ} (h0 : 0 < lam)
    {A : Set Cp.Space} (hA : MeasurableSet A)
    (h : ∀ᵐ ω ∂Cp.commonMeasure, ∀ᶠ N in atTop, Cp.epochRatio lam N ω < 1 ↔ ω ∈ A) :
    Tendsto (fun N => clockMeasure.real (raceEvent lam N)) atTop (𝓝 (Cp.commonMeasure.real A)) := by
  have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hA
    (fun N => (measurableSet_raceEvent lam N).preimage (Cp.measurable_toClock lam)) (μ := Cp.commonMeasure)
    (As := fun N => Cp.toClock lam ⁻¹' raceEvent lam N) (by
      filter_upwards [h, Cp.ae_sigma_toClock h0, Cp.ae_rho_toClock lam] with ω hω hs hr
      filter_upwards [hω] with N hN
      change sigma lam N N (Cp.toClock lam ω) < rho N (Cp.toClock lam ω) ↔ ω ∈ A
      rwa [hs N N, hr N, ← sub_neg, ← Real.exp_lt_one_iff])
  have ht := (ENNReal.tendsto_toReal (measure_ne_top Cp.commonMeasure A)).comp hlim
  simpa only [Measure.real, Function.comp_def,
    Cp.measure_clockEvent h0 (measurableSet_raceEvent lam _)] using ht

private theorem initial_hasLaw :
    HasLaw (fun ω : Cp.Space => (Cp.X ω, Cp.B ω)) ((expMeasure 1).prod (expMeasure 1))
      Cp.commonMeasure := by
  let _ := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 from one_pos)
  have hm : Measurable (fun ω : Cp.Space => (Cp.B ω, Cp.X ω)) := by
    unfold Cp.B Cp.X
    fun_prop
  refine ⟨(measurable_swap.comp hm).aemeasurable, ?_⟩
  change Cp.commonMeasure.map (Prod.swap ∘ fun ω => (Cp.B ω, Cp.X ω)) = _
  rw [← Measure.map_map measurable_swap hm, Cp.map_initial, Measure.prod_swap]

private theorem ae_initial_ne : ∀ᵐ ω ∂Cp.commonMeasure, Cp.X ω ≠ Cp.B ω := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hnull : (expMeasure 1).prod (expMeasure 1) {z : ℝ × ℝ | z.1 = z.2} = 0 := by
    let _ := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 from one_pos)
    rw [Measure.prod_apply hm]
    have hsection (x : ℝ) : (Prod.mk x) ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {x} := by
      ext y
      simp [eq_comm]
    simp [hsection, Exp.expMeasure_singleton]
  simpa only [ae_iff, not_not] using
    (initial_hasLaw.measure_eq hm).trans hnull

/-- Below criticality the extinction probability tends to zero, given Lemma 2.1. -/
theorem theorem1_subcritical_of (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (h21 : ∀ lam : ℝ, 0 < lam →
      Tendsto (fun N => clockMeasure.real {ω | sigma lam N N ω < rho N ω ∧
        ∃ t ∈ Set.Icc 0 (sigma lam N N ω), sbar lam N t ω + 1 < rProc t ω}) atTop (𝓝 0)) :
    Tendsto (fun N => prob lam N Eext) atTop (𝓝 0) := by
  apply tendsto_prob_ext_of_race h0 (h21 lam h0)
  simpa only [measureReal_empty] using tendsto_race_of_eventually h0 MeasurableSet.empty (by
    filter_upwards [Cp.ae_epochRatio_subcritical h0 h1] with ω hω
    filter_upwards [hω.eventually (eventually_ge_atTop (1 : ℝ))] with N hN
    simp [not_lt_of_ge hN])

/-- At criticality the extinction probability tends to one half, given Lemma 2.1. -/
theorem theorem1_critical_of
    (h21 : ∀ lam : ℝ, 0 < lam →
      Tendsto (fun N => clockMeasure.real {ω | sigma lam N N ω < rho N ω ∧
        ∃ t ∈ Set.Icc 0 (sigma lam N N ω), sbar lam N t ω + 1 < rProc t ω}) atTop (𝓝 0)) :
    Tendsto (fun N => prob 1 N Eext) atTop (𝓝 (1 / 2)) := by
  apply tendsto_prob_ext_of_race one_pos (h21 1 one_pos)
  let A : Set Cp.Space := {ω | Cp.X ω < Cp.B ω}
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hpair : Measurable (fun ω : Cp.Space => (Cp.X ω, Cp.B ω)) := by
    unfold Cp.X Cp.B
    fun_prop
  have hA : MeasurableSet A := hm.preimage hpair
  have hp : Cp.commonMeasure.real A = 1 / 2 := by
    rw [show Cp.commonMeasure.real A =
      ((expMeasure 1).prod (expMeasure 1)).real {z : ℝ × ℝ | z.1 < z.2} from
        initial_hasLaw.measureReal_eq hm, Exp.exp_prod_real_lt one_pos one_pos]
    norm_num
  rw [← hp]
  apply tendsto_race_of_eventually one_pos hA
  filter_upwards [Cp.ae_epochRatio_critical, Cp.ae_HG_pos, ae_initial_ne] with ω hω hpos hne
  have hB : 0 < Cp.B ω := by simpa using hpos.1 0
  rcases hne.lt_or_gt with hlt | hgt
  · filter_upwards [hω.eventually (Iio_mem_nhds ((div_lt_one hB).2 hlt))] with N hN
    exact iff_of_true hN hlt
  · filter_upwards [hω.eventually (Ioi_mem_nhds ((one_lt_div hB).2 hgt))] with N hN
    exact iff_of_false (not_lt_of_gt hN) (not_lt_of_gt hgt)

/-- Above criticality the extinction probability tends to one, given Lemma 2.1. -/
theorem theorem1_supercritical_of (lam : ℝ) (h1 : 1 < lam)
    (h21 : ∀ lam : ℝ, 0 < lam →
      Tendsto (fun N => clockMeasure.real {ω | sigma lam N N ω < rho N ω ∧
        ∃ t ∈ Set.Icc 0 (sigma lam N N ω), sbar lam N t ω + 1 < rProc t ω}) atTop (𝓝 0)) :
    Tendsto (fun N => prob lam N Eext) atTop (𝓝 1) := by
  have h0 := zero_lt_one.trans h1
  apply tendsto_prob_ext_of_race h0 (h21 lam h0)
  simpa only [probReal_univ] using tendsto_race_of_eventually h0 MeasurableSet.univ (by
    filter_upwards [Cp.ae_epochRatio_supercritical h1] with ω hω
    filter_upwards [hω.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with N hN
    exact iff_of_true hN (mem_univ ω))

end ChaseEscape.Thm
