module

public import ChaseEscape.Yule.Inversion
public import ChaseEscape.Yule.Prop13i
public import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Transfer from the Kendall construction to individual clocks -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace ChaseEscape.Yule.Transfer

private noncomputable def clockGaps (ω : ℕ → ℝ) (i : ℕ) : ℝ :=
  yuleJump ω (i + 1) - yuleJump ω i

private noncomputable def kendallGaps (lam : ℝ) (ω : ℕ → ℝ) (i : ℕ) : ℝ :=
  Y3.Lgap lam (i + 1) ω

private noncomputable def gapLaw (lam : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun i : ℕ => expMeasure (lam * ((i : ℝ) + 1))

private lemma clockGaps_law {lam : ℝ} (h0 : 0 < lam) :
    HasLaw clockGaps (gapLaw lam) (yuleMeasure lam) := by
  obtain ⟨hind, hcoord⟩ := proposition1_3_i_proof lam h0
  have hm : Measurable clockGaps := measurable_pi_iff.mpr fun i =>
    (measurable_yuleJump (i + 1)).sub (measurable_yuleJump i)
  exact hind.hasLaw_infinitePi hcoord hm.aemeasurable

private lemma kendallGaps_law {lam : ℝ} (h0 : 0 < lam) :
    HasLaw (kendallGaps lam) (gapLaw lam) Y3.P :=
  Y3.hasLaw_gapSequence h0

private def epoch (x : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, x i

@[fun_prop] private lemma measurable_epoch (j : ℕ) : Measurable (fun x => epoch x j) := by
  unfold epoch
  fun_prop

private lemma epoch_clockGaps (ω : ℕ → ℝ) (j : ℕ) :
    epoch (clockGaps ω) j = yuleJump ω j := by
  induction j with
  | zero => simp [epoch, yuleJump]
  | succ j ih =>
    change (∑ i ∈ Finset.range (j + 1), clockGaps ω i) = _
    rw [Finset.sum_range_succ]
    change epoch (clockGaps ω) j + clockGaps ω j = _
    rw [ih, clockGaps]
    ring

private noncomputable def population (x : ℕ → ℝ) (t : ℝ) : ℕ :=
  1 + {j : ℕ | 1 ≤ j ∧ epoch x j ≤ t}.ncard

@[fun_prop] private lemma measurable_population :
    Measurable (fun z : (ℕ → ℝ) × ℝ => population z.1 z.2) := by
  have hm : Measurable fun z : (ℕ → ℝ) × ℝ => {j : ℕ | 1 ≤ j ∧ epoch z.1 j ≤ z.2} := by
    apply Measurable.of_mem
    intro j
    apply measurable_to_prop
    by_cases hj : 1 ≤ j
    · simpa [hj] using
        measurableSet_le ((measurable_epoch j).comp measurable_fst) measurable_snd
    · simp [hj]
  exact (measurable_const (a := 1)).add (measurable_ncard.comp hm)

private lemma measurable_population_at {α : Type*} [MeasurableSpace α]
    {x : α → (ℕ → ℝ)} {t : α → ℝ} (hx : Measurable x) (ht : Measurable t) :
    Measurable (fun a => population (x a) (t a)) := by
  change Measurable ((fun z : (ℕ → ℝ) × ℝ => population z.1 z.2) ∘ (fun a => (x a, t a)))
  exact measurable_population.comp (hx.prodMk ht)

private lemma population_clockGaps (ω : ℕ → ℝ) (t : ℝ) :
    population (clockGaps ω) t = yuleProc ω t := by
  simp only [population, yuleProc, epoch_clockGaps]

private lemma ae_population_kendallGaps (lam : ℝ) :
    ∀ᵐ ω ∂Y3.P, ∀ t, population (kendallGaps lam ω) t = Y3.kendallCount lam ω t := by
  filter_upwards [Y3.ae_Jyule_eq_sum lam] with ω hω t
  simp only [population, Y3.kendallCount, epoch, kendallGaps, ← hω]

private noncomputable def terminal (lam : ℝ) (x : ℕ → ℝ) : ℝ :=
  limsup (fun n : ℕ => Real.exp (-lam * (n : ℝ)) * (population x n : ℝ)) atTop

@[fun_prop] private lemma measurable_terminal (lam : ℝ) : Measurable (terminal lam) := by
  unfold terminal
  apply Measurable.limsup
  intro n
  have hc : Measurable (fun k : ℕ => (k : ℝ)) := measurable_of_countable _
  exact measurable_const.mul
    (hc.comp (measurable_population_at measurable_id (measurable_const (a := (n : ℝ)))))

private lemma ae_terminal_kendallGaps {lam : ℝ} (h0 : 0 < lam) :
    (fun ω => terminal lam (kendallGaps lam ω)) =ᵐ[Y3.P] (fun ω => ω 0) := by
  filter_upwards [ae_population_kendallGaps lam, Y3.ae_tendsto_kendallCount h0] with ω hpop hlim
  have hn := hlim.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact (show Tendsto (fun n : ℕ => Real.exp (-lam * (n : ℝ)) *
      (population (kendallGaps lam ω) n : ℝ)) atTop (𝓝 (ω 0)) by
    simpa only [Function.comp_def, hpop] using hn).limsup_eq

private lemma transfer_ae {lam : ℝ} (h0 : 0 < lam) {p : (ℕ → ℝ) → Prop}
    (hp : MeasurableSet {x | p x}) (h : ∀ᵐ ω ∂Y3.P, p (kendallGaps lam ω)) :
    ∀ᵐ ω ∂yuleMeasure lam, p (clockGaps ω) :=
  ((clockGaps_law h0).ae_iff (measurableSet_setOfPred.mp hp)).mpr
    (((kendallGaps_law h0).ae_iff (measurableSet_setOfPred.mp hp)).mp h)

private lemma transfer_law {lam : ℝ} (h0 : 0 < lam) {α : Type*} [MeasurableSpace α]
    {f : (ℕ → ℝ) → α} (hf : Measurable f) :
    IdentDistrib (fun ω => f (clockGaps ω)) (fun ω => f (kendallGaps lam ω))
      (yuleMeasure lam) Y3.P :=
  ((clockGaps_law h0).identDistrib (kendallGaps_law h0)).comp hf

private lemma ae_epoch_ratio {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ ω ∂yuleMeasure lam,
      0 < terminal lam (clockGaps ω) ∧
        Tendsto (fun j => terminal lam (clockGaps ω) * Real.exp (lam * yuleJump ω j) /
          (j : ℝ)) atTop (𝓝 1) := by
  simp only [← epoch_clockGaps]
  refine transfer_ae h0 (p := fun x => 0 < terminal lam x ∧
    Tendsto (fun j : ℕ => terminal lam x * Real.exp (lam * epoch x j) / (j : ℝ))
      atTop (𝓝 1)) ?_ ?_
  · have hm (j : ℕ) : Measurable (fun x =>
        terminal lam x * Real.exp (lam * epoch x j) / (j : ℝ)) := by
      exact ((measurable_terminal lam).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_epoch j)))).div_const _
    exact (measurableSet_lt measurable_const (measurable_terminal lam)).inter
      (measurableSet_tendsto_fun hm measurable_const)
  · filter_upwards [Y3.ae_pos, Y3.ae_H_div, Y3.ae_Jyule_eq_sum lam,
      ae_terminal_kendallGaps h0] with ω hpos hH hepoch hterminal
    change terminal lam (kendallGaps lam ω) = ω 0 at hterminal
    rw [hterminal]
    refine ⟨hpos 0, hH.congr fun j => ?_⟩
    rw [show epoch (kendallGaps lam ω) j = Y3.Jyule lam j ω from (hepoch j).symm]
    have hsum : 0 < Y3.H j ω := by
      induction j with
      | zero => simpa only [Y3.H_zero] using hpos 0
      | succ j ih => rw [Y3.H_succ]; exact add_pos ih (hpos (j + 1))
    rw [Y3.Jyule, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul,
      Real.exp_log (div_pos hsum (hpos 0)), mul_div_cancel₀ _ (hpos 0).ne']

private lemma ae_tendsto_clock_terminal {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ ω ∂yuleMeasure lam,
      Tendsto (fun t : ℝ => Real.exp (-lam * t) * yuleProc ω t) atTop
        (𝓝 (terminal lam (clockGaps ω))) := by
  filter_upwards [ae_epoch_ratio h0, ae_strictMono_yuleJump h0, ae_yuleJump_tendsto_atTop h0]
    with ω hratio hmono hdiv
  obtain ⟨hb, hratio⟩ := hratio
  let b := terminal lam (clockGaps ω)
  let scale (t : ℝ) := b * Real.exp (lam * t)
  have hscale : StrictMono scale :=
    fun s t hst => mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hst h0)) hb
  have hscaleTop : Tendsto scale atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop h0)).const_mul_atTop hb
  have hinv := Inversion.tendsto_ncard_le_div (hscale.comp hmono) hratio hscaleTop
  have hlim := hinv.const_mul b
  simp only [mul_one] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  change b * (({j : ℕ | scale (yuleJump ω j) ≤ scale t}.ncard : ℝ) / scale t) = _
  -- The count in the inversion includes the zero epoch.
  have heq : {j : ℕ | scale (yuleJump ω j) ≤ scale t} =
      insert 0 {j : ℕ | 1 ≤ j ∧ yuleJump ω j ≤ t} := by
    ext j
    simp only [mem_ofPred_eq, hscale.le_iff_le, mem_insert_iff]
    by_cases hj : j = 0
    · simp [hj, yuleJump, ht]
    · simp [hj, Nat.one_le_iff_ne_zero.mpr hj]
  have hfin : {j : ℕ | 1 ≤ j ∧ yuleJump ω j ≤ t}.Finite := by
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hdiv.eventually (eventually_gt_atTop t))
    exact (finite_Iio n).subset fun j hj => lt_of_not_ge fun h => (hn j h).not_ge hj.2
  rw [heq, Set.ncard_insert_of_notMem (by simp) hfin, yuleProc, Nat.add_comm 1,
    show scale t = b * Real.exp (lam * t) from rfl, neg_mul, Real.exp_neg]
  have hb0 : b ≠ 0 := hb.ne'
  rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hb0, div_eq_mul_inv, mul_comm]

private lemma ae_yuleTerminal_eq {lam : ℝ} (h0 : 0 < lam) :
    yuleTerminal lam =ᵐ[yuleMeasure lam] (fun ω => terminal lam (clockGaps ω)) :=
  (ae_tendsto_clock_terminal h0).mono fun _ h => h.limUnder_eq

/-- The probability of a given population at a deterministic time agrees with Kendall's. -/
theorem measureReal_count_eq {lam : ℝ} (h0 : 0 < lam) (t : ℝ) (k : ℕ) :
    (yuleMeasure lam).real {ω | yuleProc ω t = k} =
      Y3.P.real {ω | Y3.kendallCount lam ω t = k} := by
  have hf : Measurable (fun x => population x t) :=
    measurable_population_at measurable_id (measurable_const (a := t))
  have hlaw := transfer_law h0 hf
  have hk : (fun ω => population (kendallGaps lam ω) t) =ᵐ[Y3.P]
      (fun ω => Y3.kendallCount lam ω t) :=
    (ae_population_kendallGaps lam).mono fun _ h => h t
  have hs : MeasurableSet {n : ℕ | n = k} := measurableSet_singleton k
  simpa only [measureReal_def, preimage_ofPred_eq, population_clockGaps] using
    congrArg ENNReal.toReal
      ((hlaw.trans (IdentDistrib.of_ae_eq hlaw.aemeasurable_snd hk)).measure_mem_eq hs)

/-- The exponentially rescaled individual-clock population converges to its terminal value. -/
theorem ae_tendsto_terminal {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ ω ∂yuleMeasure lam, Tendsto (fun t : ℝ => Real.exp (-lam * t) * yuleProc ω t)
      atTop (𝓝 (yuleTerminal lam ω)) := by
  filter_upwards [ae_tendsto_clock_terminal h0, ae_yuleTerminal_eq h0] with ω hlim heq
  rw [heq]
  exact hlim

/-- The terminal value of the individual-clock process has unit exponential law. -/
theorem hasLaw_terminal {lam : ℝ} (h0 : 0 < lam) :
    HasLaw (yuleTerminal lam) (expMeasure 1) (yuleMeasure lam) := by
  have hlaw := transfer_law h0 (measurable_terminal lam)
  have hk := (Y3.hasLaw_kendallCoordinate 0).congr (ae_terminal_kendallGaps h0)
  exact (hlaw.symm.hasLaw hk).congr (ae_yuleTerminal_eq h0)

/-- Finite population observations and the terminal value have the Kendall joint law.
The observation times may depend measurably on the terminal value. -/
theorem identDistrib_counts_terminal {lam : ℝ} (h0 : 0 < lam) {k : ℕ}
    (t : Fin k → ℝ → ℝ) (ht : ∀ i, Measurable (t i)) :
    IdentDistrib
      (fun ω => ((fun i => yuleProc ω (t i (yuleTerminal lam ω))), yuleTerminal lam ω))
      (fun ω => ((fun i => Y3.kendallCount lam ω (t i (ω 0))), ω 0))
      (yuleMeasure lam) Y3.P := by
  let f (x : ℕ → ℝ) := ((fun i => population x (t i (terminal lam x))), terminal lam x)
  have hf : Measurable f := by
    have hm (i : Fin k) : Measurable (fun x => population x (t i (terminal lam x))) :=
      measurable_population_at measurable_id ((ht i).comp (measurable_terminal lam))
    exact (measurable_pi_iff.mpr hm).prodMk (measurable_terminal lam)
  have hy : (fun ω => ((fun i => yuleProc ω (t i (yuleTerminal lam ω))), yuleTerminal lam ω))
      =ᵐ[yuleMeasure lam] (fun ω => f (clockGaps ω)) := by
    filter_upwards [ae_yuleTerminal_eq h0] with ω hω
    simp only [f, hω, population_clockGaps]
  have hk : (fun ω => f (kendallGaps lam ω)) =ᵐ[Y3.P]
      (fun ω => ((fun i => Y3.kendallCount lam ω (t i (ω 0))), ω 0)) := by
    filter_upwards [ae_terminal_kendallGaps h0, ae_population_kendallGaps lam] with ω hb hp
    simp only [f, hb, hp]
  have hlaw := transfer_law h0 hf
  exact ((IdentDistrib.of_ae_eq hlaw.aemeasurable_fst hy.symm).symm.trans hlaw).trans
    (IdentDistrib.of_ae_eq hlaw.aemeasurable_snd hk)

end ChaseEscape.Yule.Transfer
