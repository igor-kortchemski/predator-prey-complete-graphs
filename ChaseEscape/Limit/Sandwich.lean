module

public import ChaseEscape.Limit.CommonSpace
public import ChaseEscape.Clocks.Prop12
public import ChaseEscape.Est.Lemma31
public import ChaseEscape.Prob.Inversion
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import ChaseEscape.Calc.Exp

/-! The survivor count sandwich and its limits on the common Kendall space. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ChaseEscape.Dn

/-- Width of the terminal time interval in the sandwich. -/
noncomputable def hN (N : ℕ) : ℝ := 1 / Real.log N

/-- The subcritical normalization. -/
noncomputable def dN (lam : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (1 - lam)

/-- The cutoff in Poisson time corresponding to the clock time `ρ_N - h`. -/
noncomputable def threshold (lam : ℝ) (N : ℕ) (h : ℝ) (ω : Cp.Space) : ℝ :=
  Cp.H N ω * (Cp.X ω / Cp.G N ω) ^ lam * Real.exp (lam * h)

/-- The finite strict-subthreshold count in the sandwich. -/
noncomputable def W (lam : ℝ) (N : ℕ) (h : ℝ) (ω : Cp.Space) : ℕ :=
  ((Finset.range N).filter fun j => Cp.H j ω < threshold lam N h ω).card

/-- The final susceptible count on the common space. -/
noncomputable def survivor (lam : ℝ) (N : ℕ) (ω : Cp.Space) : ℕ :=
  S (mergeFinal lam N (Cp.toClock lam ω))

/-- The first crossing event on the common space. -/
def firstBad (lam : ℝ) (N : ℕ) : Set Cp.Space :=
  Cp.toClock lam ⁻¹' A2.crossing lam N 1

/-- Early crossings at indices at least two on the common space. -/
def earlyBad (lam : ℝ) (N : ℕ) : Set Cp.Space :=
  Cp.toClock lam ⁻¹' Est.earlyCrossingsFrom lam N 2

private theorem sN_eq_card (lam : ℝ) (N : ℕ) (t : ℝ) (ω : ClockSpace) :
    sN lam N t ω = ((Finset.Icc 1 N).filter fun k => t < sigma lam N k ω).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc 1 N) (p := fun k => sigma lam N k ω ≤ t)
  simp only [not_le, Nat.card_Icc, Nat.add_sub_cancel] at h
  unfold sN sbar
  omega

private theorem sN_anti (lam : ℝ) (N : ℕ) (ω : ClockSpace) :
    Antitone (fun t => sN lam N t ω) := by
  intro t u htu
  change sN lam N u ω ≤ sN lam N t ω
  rw [sN_eq_card, sN_eq_card]
  exact Finset.card_le_card fun k hk =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,
      htu.trans_lt (Finset.mem_filter.mp hk).2⟩

private theorem clock_bounds {lam : ℝ} (h0 : 0 < lam) {N : ℕ} {ω : ClockSpace}
    (hw : K1.Good lam N ω) :
    sN lam N (rho N ω) ω ≤ S (mergeFinal lam N ω) ∧
      (ω ∉ A2.crossing lam N 1 → ω ∉ Est.earlyCrossingsFrom lam N 2 →
        S (mergeFinal lam N ω) ≤ sN lam N (rho N ω - hN N) ω) := by
  classical
  rw [K2.mergeFinal_at_stop h0 hw]
  change sN lam N (rho N ω) ω ≤ sN lam N (stopTime lam N ω) ω ∧ _
  by_cases hc : ∃ k, K2.Crosses lam N ω k
  · have hk := Nat.find_spec hc
    rw [K2.stopTime_of_crossing h0 hw hc]
    refine ⟨sN_anti lam N ω ((K1.rho_strictMono hw.birth_pos).monotone hk.2.1), ?_⟩
    intro hf he
    apply sN_anti
    by_contra! h
    have hk2 : 2 ≤ Nat.find hc := by
      by_contra! hsmall
      have heq : Nat.find hc = 1 := by have := hk.1; omega
      exact hf (heq ▸ hk.2.2)
    apply he
    simp only [Est.earlyCrossingsFrom, Set.mem_iUnion, Finset.mem_Icc, A2.earlyCrossing,
      A2.crossing, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨Nat.find hc, ⟨hk2, hk.2.1⟩, hk.2.2, by unfold hN at h; linarith⟩
  · have hlast : sigma lam N N ω ≤ rho N ω := by
      by_cases hN : N = 0
      · simp [hN, K1.sigma_zero, K1.rho_zero]
      · exact le_of_not_gt fun h => hc ⟨N, Nat.pos_of_ne_zero hN, le_rfl, h⟩
    rw [K2.stopTime_of_no_crossing hc]
    refine ⟨sN_anti lam N ω hlast, fun _ _ => ?_⟩
    have hz : sN lam N (sigma lam N N ω) ω = 0 := by
      rw [sN_eq_card]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨hk, hlt⟩ := Finset.mem_filter.mp hk
      have hle := (Finset.mem_Icc.mp hk).2
      exact hlt.not_ge ((K1.sigma_strictMonoOn h0 N hw.death_pos).monotoneOn
        hle (Set.mem_Iic.mpr le_rfl) hle)
    rw [hz]
    exact Nat.zero_le _

private theorem epoch_lt_iff {lam : ℝ} (h0 : 0 < lam) {N k : ℕ} {h : ℝ} {ω : Cp.Space}
    (hp : (∀ j, 0 < Cp.H j ω) ∧ (∀ j, 0 < Cp.G j ω)) :
    Cp.rhoStar N ω - h < Cp.sigmaStar lam N k ω ↔
      Cp.H (N - k) ω < threshold lam N h ω := by
  have hx : 0 < Cp.X ω := by simpa using hp.2 0
  have hg := hp.2 N
  have hn := hp.1 N
  have hk := hp.1 (N - k)
  have ht : 0 < threshold lam N h ω := by unfold threshold; positivity
  rw [← Real.log_lt_log_iff hk ht]
  unfold Cp.rhoStar Cp.sigmaStar threshold
  rw [Real.log_mul (mul_ne_zero hn.ne' (Real.rpow_pos_of_pos (div_pos hx hg) _).ne')
      (Real.exp_ne_zero _),
    Real.log_mul hn.ne' (Real.rpow_pos_of_pos (div_pos hx hg) _).ne',
    Real.log_rpow (div_pos hx hg), Real.log_exp,
    Real.log_div hx.ne' hg.ne', Real.log_div hg.ne' hx.ne', Real.log_div hn.ne' hk.ne',
    inv_mul_eq_div, lt_div_iff₀ h0]
  constructor <;> intro hh <;> linarith

/-- The shifted susceptible clock count agrees almost surely with the Poisson count. -/
theorem ae_sN_eq_W {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ ω ∂Cp.commonMeasure, ∀ N h,
      sN lam N (rho N (Cp.toClock lam ω) - h) (Cp.toClock lam ω) = W lam N h ω := by
  classical
  filter_upwards [Cp.ae_HG_pos, Cp.ae_rho_toClock lam, Cp.ae_sigma_toClock h0] with ω hp hr hs N h
  rw [sN_eq_card, W]
  refine Finset.card_bij' (fun k _ => N - k) (fun j _ => N - j) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      (epoch_lt_iff h0 hp).mp (by simpa only [hr N, hs N k] using hk.2)⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩, ?_⟩
    rw [hr N, hs N (N - j), epoch_lt_iff h0 hp]
    convert hj.2 using 2
    omega
  · intro k hk
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
    omega
  · intro j hj
    have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    omega

/-- On a common conull set the lower bound holds for every size, and the upper bound holds
outside the two exceptional events. -/
theorem ae_sandwich {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ ω ∂Cp.commonMeasure, ∀ N,
      W lam N 0 ω ≤ survivor lam N ω ∧
      (ω ∉ firstBad lam N → ω ∉ earlyBad lam N → survivor lam N ω ≤ W lam N (hN N) ω) := by
  have hg : ∀ᵐ ω ∂Cp.commonMeasure, ∀ N, K1.Good lam N (Cp.toClock lam ω) :=
    ae_all_iff.mpr fun N =>
      (Cp.measurePreserving_toClock h0).quasiMeasurePreserving.ae (K1.ae_good lam N)
  filter_upwards [hg, ae_sN_eq_W h0] with ω hg hw N
  have hb := clock_bounds h0 (hg N)
  rw [← hw N 0, ← hw N (hN N), sub_zero]
  exact hb

/-- The lower bound in the original death-chain clock. -/
theorem ae_clock_lower {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ ω ∂Cp.commonMeasure, ∀ N,
      sN lam N (rho N (Cp.toClock lam ω)) (Cp.toClock lam ω) ≤ survivor lam N ω := by
  filter_upwards [ae_sandwich h0, ae_sN_eq_W h0] with ω hb hw N
  have heq := hw N 0
  rw [sub_zero] at heq
  rw [heq]
  exact (hb N).1

private theorem ae_firstBad_eventually_absent {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ ω ∂Cp.commonMeasure, ∀ᶠ N in atTop, ω ∉ firstBad lam N := by
  have hg := (Cp.measurePreserving_toClock h0).quasiMeasurePreserving.ae (K1.ae_good lam 1)
  filter_upwards [Cp.ae_HG_div, Cp.ae_sigma_toClock h0, Cp.ae_HG_pos, hg] with ω hdiv hs hp hg
  have hshift := (tendsto_add_atTop_iff_nat 1).2 hdiv.1
  have hn : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    simpa [add_comm] using (tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) 0 1 (d := 1) one_ne_zero)
  have hratio : Tendsto (fun n : ℕ => Cp.H (n + 1) ω / Cp.H n ω) atTop (𝓝 1) := by
    have hh := (hshift.div hdiv.1 one_ne_zero).mul hn
    simp only [div_one, mul_one] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change Cp.H (n + 1) ω / ((n + 1 : ℕ) : ℝ) / (Cp.H n ω / (n : ℝ)) *
      (((n : ℝ) + 1) / n) = _
    push_cast
    field_simp [(hp.1 n).ne', hnr, show (n : ℝ) + 1 ≠ 0 by positivity]
  have hσ : Tendsto (fun n : ℕ => sigma lam (n + 1) 1 (Cp.toClock lam ω)) atTop (𝓝 0) := by
    have hh := ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).const_mul lam⁻¹
    simp only [Real.log_one, mul_zero] at hh
    apply hh.congr
    intro n
    rw [hs, Cp.sigmaStar, Nat.add_sub_cancel]
    rfl
  have hr : 0 < rho 1 (Cp.toClock lam ω) := by
    simpa only [K1.rho_zero] using K1.rho_strictMono hg.birth_pos (Nat.zero_lt_succ 0)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hσ.eventually (Iio_mem_nhds hr))
  refine eventually_atTop.mpr ⟨M + 1, ?_⟩
  intro N hN
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  exact fun hc => (hM n (by omega)).not_gt hc

private theorem measurable_earlyCrossingsFrom (lam : ℝ) (N : ℕ) :
    MeasurableSet (Est.earlyCrossingsFrom lam N 2) := by
  unfold Est.earlyCrossingsFrom A2.earlyCrossing A2.crossing
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    (measurableSet_lt (K1.measurable_rho k) (K1.measurable_sigma lam N k)).inter
      (measurableSet_le measurable_const ((K1.measurable_rho N).sub (K1.measurable_rho k)))

private theorem ae_earlyBad_eventually_absent {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ ω ∂Cp.commonMeasure, ∀ᶠ N in atTop, ω ∉ earlyBad lam N := by
  obtain ⟨C, hC, hbound⟩ := Est.lemma3_1_proof lam h0
  have hs : Summable (fun n : ℕ => C * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left C
  have hb (n : ℕ) : Cp.commonMeasure (earlyBad lam (n + 1)) ≤
      ENNReal.ofReal (C * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    rw [earlyBad, Cp.measure_clockEvent h0 (measurable_earlyCrossingsFrom lam _),
      ← ofReal_measureReal (μ := clockMeasure)]
    apply ENNReal.ofReal_le_ofReal
    rw [← measureReal_congr (Est.earlyCrossingsFrom_two_ae lam h0 (n + 1)), mul_one_div]
    exact hbound _ (Nat.succ_pos n)
  have hsum := ((summable_nat_add_iff 1).mpr hs).tsum_ofReal_lt_top
  have he := ae_eventually_notMem
    (ne_top_of_le_ne_top hsum.ne (ENNReal.tsum_le_tsum hb))
  filter_upwards [he] with ω hω
  obtain ⟨M, hM⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨M + 1, ?_⟩
  intro N hN
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  exact hM n (by omega)

/-- The sandwich holds eventually almost surely. -/
theorem ae_eventually_sandwich {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ ω ∂Cp.commonMeasure, ∀ᶠ N in atTop,
      W lam N 0 ω ≤ survivor lam N ω ∧ survivor lam N ω ≤ W lam N (hN N) ω := by
  filter_upwards [ae_sandwich h0, ae_firstBad_eventually_absent h0,
    ae_earlyBad_eventually_absent h0] with ω hb hf he
  filter_upwards [hf, he] with N hf he using ⟨(hb N).1, (hb N).2 hf he⟩

private theorem hN_tendsto : Tendsto hN atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => 1 / Real.log n) atTop (𝓝 0)
  rw [show (fun n : ℕ => 1 / Real.log n) = (Real.log ∘ (Nat.cast : ℕ → ℝ))⁻¹ from
    funext fun _ => one_div _]
  exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

private theorem threshold_div_tendsto {lam : ℝ} {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    {ω : Cp.Space} (hx : 0 < Cp.X ω) (hg : ∀ j, 0 < Cp.G j ω)
    (hH : Tendsto (fun N => Cp.H N ω / (N : ℝ)) atTop (𝓝 1))
    (hG : Tendsto (fun N => Cp.G N ω / (N : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun N => threshold lam N (h N) ω / dN lam N) atTop (𝓝 (Cp.X ω ^ lam)) := by
  have hbase := (tendsto_const_nhds (x := Cp.X ω)).div hG one_ne_zero
  have hfac := (hH.mul (hbase.rpow_const (p := lam) (.inl (by simpa using hx.ne')))).mul
    ((hh.const_mul lam).rexp)
  simp only [div_one, one_mul, mul_zero, Real.exp_zero, mul_one] at hfac
  apply hfac.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  change Cp.H N ω / (N : ℝ) * (Cp.X ω / (Cp.G N ω / (N : ℝ))) ^ lam *
    Real.exp (lam * h N) = threshold lam N (h N) ω / dN lam N
  dsimp only [threshold, dN]
  rw [Real.rpow_sub hn, Real.rpow_one, Real.div_rpow hx.le (div_nonneg (hg N).le hn.le),
    Real.div_rpow (hg N).le hn.le, Real.div_rpow hx.le (hg N).le]
  field_simp [Real.rpow_pos_of_pos hn lam |>.ne', Real.rpow_pos_of_pos (hg N) lam |>.ne']

private theorem ae_H_strictMono : ∀ᵐ ω ∂Cp.commonMeasure, StrictMono (fun j => Cp.H j ω) := by
  have hp := (measurePreserving_fst (μ := Y3.P) (ν := Y3.P)).quasiMeasurePreserving.ae Y3.ae_pos
  filter_upwards [hp] with ω hp
  apply strictMono_nat_of_lt_succ
  intro j
  change Y3.H j ω.1 < Y3.H (j + 1) ω.1
  rw [Y3.H_succ]
  exact lt_add_of_pos_right _ (hp _)

private theorem W_eq_ncard {lam : ℝ} {N : ℕ} {h : ℝ} {ω : Cp.Space}
    (hm : Monotone (fun j => Cp.H j ω)) (ht : threshold lam N h ω ≤ Cp.H N ω) :
    W lam N h ω = {j | Cp.H j ω < threshold lam N h ω}.ncard := by
  rw [W, ← Set.ncard_coe_finset]
  congr 1
  ext j
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq]
  exact ⟨And.right, fun hj => ⟨lt_of_not_ge fun hjN => hj.not_ge
    (ht.trans (hm hjN)), hj⟩⟩

/-- Below criticality both sandwich counts, divided by the normalization, converge almost surely.
The shift can be any deterministic sequence tending to zero. -/
theorem ae_W_subcritical {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) :
    ∀ᵐ ω ∂Cp.commonMeasure, Tendsto (fun N => (W lam N (h N) ω : ℝ) / dN lam N)
      atTop (𝓝 (Cp.X ω ^ lam)) := by
  filter_upwards [Cp.ae_HG_pos, Cp.ae_HG_div, ae_H_strictMono] with ω hp hd hm
  let y := fun N => threshold lam N (h N) ω
  have hx : 0 < Cp.X ω := by simpa using hp.2 0
  have hr : Tendsto (fun N => y N / dN lam N) atTop (𝓝 (Cp.X ω ^ lam)) :=
    threshold_div_tendsto hh hx hp.2 hd.1 hd.2
  have hyp (N : ℕ) : 0 < y N :=
    mul_pos (mul_pos (hp.1 N) (Real.rpow_pos_of_pos (div_pos hx (hp.2 N)) _)) (Real.exp_pos _)
  have hy : Tendsto y atTop atTop := by
    have hdn : Tendsto (dN lam) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr h1)).comp tendsto_natCast_atTop_atTop
    refine (hr.pos_mul_atTop (Real.rpow_pos_of_pos hx _) hdn).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hn
    have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn' _).ne'
  have hyr : Tendsto (fun N => y N / (N : ℝ)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun N : ℕ => (N : ℝ) ^ (-lam)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop h0).comp tendsto_natCast_atTop_atTop
    have hh := hr.mul hneg
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hn
    have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
    rw [dN, Real.rpow_sub hn', Real.rpow_one, Real.rpow_neg hn'.le]
    field_simp [Real.rpow_pos_of_pos hn' lam |>.ne']
  have hle : ∀ᶠ N in atTop, y N ≤ Cp.H N ω := by
    filter_upwards [hyr.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hd.1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with N hyN hHN
    by_contra! h
    exact (hyN.trans hHN).not_ge (div_le_div_of_nonneg_right h.le (Nat.cast_nonneg N))
  have hi := (Inversion.tendsto_ncard_lt_div hm hd.1 hy).mul hr
  rw [one_mul] at hi
  apply hi.congr'
  filter_upwards [hle] with N hN
  rw [div_mul_div_cancel₀ (hyp N).ne', W_eq_ncard hm.monotone hN]

/-- The critical limiting number of infection-stream arrivals below the recovery initial value. -/
noncomputable def criticalCount (ω : Cp.Space) : ℕ :=
  {j | Cp.H j ω < Cp.X ω}.ncard

private theorem measurable_H (j : ℕ) : Measurable (Cp.H j) :=
  (Y3.measurable_H j).comp measurable_fst

private theorem measurable_X : Measurable Cp.X :=
  (measurable_pi_apply 0).comp measurable_snd

/-- The critical limiting count is measurable. -/
theorem measurable_criticalCount : Measurable criticalCount := by
  apply measurable_ncard.comp
  rw [measurable_set_iff]
  exact fun j => measurableSet_setOfPred.mp (measurableSet_lt (measurable_H j) measurable_X)

private theorem ae_X_ne_H : ∀ᵐ ω ∂Cp.commonMeasure, ∀ j, Cp.X ω ≠ Cp.H j ω := by
  rw [ae_all_iff]
  intro j
  rw [ae_iff]
  simp only [not_not]
  change Y3.P.prod Y3.P {ω : Cp.Space | Cp.X ω = Cp.H j ω} = 0
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_X (measurable_H j))]
  have hs (w : ℕ → ℝ) :
      Y3.P (Prod.mk w ⁻¹' {ω : Cp.Space | Cp.X ω = Cp.H j ω}) = 0 := by
    calc
      _ = expMeasure 1 {x | x = Y3.H j w} :=
        (Y3.hasLaw_kendallCoordinate 0).measure_eq (p := fun x => x = Y3.H j w)
          (measurableSet_singleton _)
      _ = 0 := Exp.expMeasure_singleton 1 _
  have heq (w : ℕ → ℝ) : Y3.P {a | Cp.X (w, a) = Cp.H j (w, a)} = 0 := hs w
  simp [heq]

/-- At criticality either count eventually equals the limiting count, for shifts tending to zero. -/
theorem ae_W_critical {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) :
    ∀ᵐ ω ∂Cp.commonMeasure, ∀ᶠ N in atTop, W 1 N (h N) ω = criticalCount ω := by
  filter_upwards [Cp.ae_HG_pos, Cp.ae_HG_div, ae_H_strictMono, ae_X_ne_H]
    with ω hp hd hm hne
  have hx : 0 < Cp.X ω := by simpa using hp.2 0
  have ht := threshold_div_tendsto (lam := 1) hh hx hp.2 hd.1 hd.2
  simp only [dN, sub_self, Real.rpow_zero, div_one, Real.rpow_one] at ht
  have hH : Tendsto (fun N => Cp.H N ω) atTop atTop := by
    refine (hd.1.pos_mul_atTop zero_lt_one tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact div_mul_cancel₀ _ (by exact_mod_cast hN.ne')
  have hn := Inversion.eventually_ncard_lt_eq hm hH ht (c := Cp.X ω)
    (fun ⟨j, hj⟩ => hne j hj.symm)
  filter_upwards [hn, ht.eventually (Iio_mem_nhds (lt_add_one (Cp.X ω))),
    hH.eventually_ge_atTop (Cp.X ω + 1)] with N hn htN hHN
  exact (W_eq_ncard hm.monotone (htN.le.trans hHN)).trans hn

/-- Above criticality either count is eventually zero, for shifts tending to zero. -/
theorem ae_W_supercritical {lam : ℝ} (h1 : 1 < lam)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) :
    ∀ᵐ ω ∂Cp.commonMeasure, ∀ᶠ N in atTop, W lam N (h N) ω = 0 := by
  filter_upwards [Cp.ae_HG_pos, Cp.ae_HG_div, ae_H_strictMono] with ω hp hd hm
  have hx : 0 < Cp.X ω := by simpa using hp.2 0
  have ht := threshold_div_tendsto (lam := lam) hh hx hp.2 hd.1 hd.2
  have hdn : Tendsto (dN lam) atTop (𝓝 0) := by
    change Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - lam)) atTop (𝓝 0)
    simpa only [neg_sub, Function.comp_def] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr h1)).comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun N => threshold lam N (h N) ω) atTop (𝓝 0) := by
    rw [← mul_zero (Cp.X ω ^ lam)]
    apply (ht.mul hdn).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hn' : 0 < (N : ℝ) := by exact_mod_cast hN
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn' _).ne'
  filter_upwards [hy.eventually (Iio_mem_nhds (hp.1 0))] with N hN
  rw [W, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro j hj
  exact (Finset.mem_filter.mp hj).2.not_ge
    (hN.le.trans (hm.monotone (Nat.zero_le j)))

/-- The subcritical survivor count converges almost surely on the common space. -/
theorem ae_survivor_subcritical {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∀ᵐ ω ∂Cp.commonMeasure, Tendsto (fun N => (survivor lam N ω : ℝ) / dN lam N)
      atTop (𝓝 (Cp.X ω ^ lam)) := by
  filter_upwards [ae_W_subcritical h0 h1 (h := fun _ => 0) tendsto_const_nhds,
    ae_W_subcritical h0 h1 hN_tendsto, ae_eventually_sandwich h0] with ω hl hu hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · exact hs.mono fun N h =>
      div_le_div_of_nonneg_right (Nat.cast_le.mpr h.1) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  · exact hs.mono fun N h =>
      div_le_div_of_nonneg_right (Nat.cast_le.mpr h.2) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-- The critical survivor count eventually equals the limiting count almost surely. -/
theorem ae_survivor_critical :
    ∀ᵐ ω ∂Cp.commonMeasure, ∀ᶠ N in atTop, survivor 1 N ω = criticalCount ω := by
  filter_upwards [ae_W_critical (h := fun _ => 0) tendsto_const_nhds,
    ae_W_critical hN_tendsto, ae_eventually_sandwich one_pos] with ω hl hu hs
  filter_upwards [hl, hu, hs] with N hl hu hs
  exact le_antisymm (hs.2.trans_eq hu) (hl.symm.trans_le hs.1)

/-- The supercritical survivor count is eventually zero almost surely. -/
theorem ae_survivor_supercritical {lam : ℝ} (h1 : 1 < lam) :
    ∀ᵐ ω ∂Cp.commonMeasure, ∀ᶠ N in atTop, survivor lam N ω = 0 := by
  filter_upwards [ae_W_supercritical h1 hN_tendsto,
    ae_eventually_sandwich (zero_lt_one.trans h1)] with ω hz hs
  filter_upwards [hz, hs] with N hz hs
  exact Nat.eq_zero_of_le_zero (hs.2.trans_eq hz)

private theorem measurable_coupledFinal (lam : ℝ) (N : ℕ) :
    Measurable (mergeFinal lam N ∘ Cp.toClock lam) :=
  (K1.measurable_mergeFinal lam N).comp (Cp.measurable_toClock lam)

private theorem measurable_survivor (lam : ℝ) (N : ℕ) : Measurable (survivor lam N) :=
  (measurable_of_countable S).comp (measurable_coupledFinal lam N)

private theorem measurable_normalized (lam : ℝ) (N : ℕ) :
    Measurable (fun ω => (survivor lam N ω : ℝ) / dN lam N) :=
  ((measurable_of_countable ((↑) : ℕ → ℝ)).comp (measurable_survivor lam N)).div_const _

/-- Subcritical convergence in probability on the common space. -/
theorem survivor_tendstoInMeasure_subcritical {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    TendstoInMeasure Cp.commonMeasure (fun N ω => (survivor lam N ω : ℝ) / dN lam N)
      atTop (fun ω => Cp.X ω ^ lam) :=
  tendstoInMeasure_of_tendsto_ae (fun N => (measurable_normalized lam N).aestronglyMeasurable)
    (ae_survivor_subcritical h0 h1)

private theorem map_coupledFinal {α : Type*} [MeasurableSpace α] {lam : ℝ} (h0 : 0 < lam)
    (N : ℕ) (f : State → α) :
    Cp.commonMeasure.map (f ∘ mergeFinal lam N ∘ Cp.toClock lam) =
      ((finalLaw lam N).map f : Measure α) := by
  rw [ProbabilityMeasure.toMeasure_map, ← Measure.map_map (measurable_of_countable f)
    (measurable_coupledFinal lam N), Cp.map_mergeFinal h0 N]
  rfl

/-- The subcritical limit law of the normalized final-PMF observable, expressed as the
common-space pushforward. -/
theorem theorem2_i_commonLaw (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    ConvInDist (fun N => lawOf lam N fun x => (S x : ℝ) / (N : ℝ) ^ (1 - lam))
      (ProbabilityMeasure.map (⟨Cp.commonMeasure, inferInstance⟩ : ProbabilityMeasure Cp.Space)
        (fun ω => Cp.X ω ^ lam)) := by
  have hm : Measurable (fun ω => Cp.X ω ^ lam) :=
    (Real.continuous_rpow_const h0.le).measurable.comp measurable_X
  have ht := (tendstoInDistribution_of_ae_tendsto
    (fun N => (measurable_normalized lam N).aemeasurable) hm.aemeasurable
    (ae_survivor_subcritical h0 h1)).tendsto
  refine ht.congr (fun N => ProbabilityMeasure.toMeasure_injective ?_)
  exact map_coupledFinal h0 N (fun x => (S x : ℝ) / dN lam N)

/-- The critical final-PMF count converges weakly on the natural numbers to the
common-space count law. -/
theorem survivor_law_critical :
    Tendsto (fun N => (finalLaw 1 N).map S) atTop
      (𝓝 (ProbabilityMeasure.map (⟨Cp.commonMeasure, inferInstance⟩ : ProbabilityMeasure Cp.Space)
        criticalCount)) := by
  have hlim : ∀ᵐ ω ∂Cp.commonMeasure, Tendsto (fun N => survivor 1 N ω)
      atTop (𝓝 (criticalCount ω)) := by
    filter_upwards [ae_survivor_critical] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun _ h => h.symm)
  have ht := (tendstoInDistribution_of_ae_tendsto
    (fun N => (measurable_survivor 1 N).aemeasurable)
    measurable_criticalCount.aemeasurable hlim).tendsto
  refine ht.congr (fun N => ProbabilityMeasure.toMeasure_injective ?_)
  exact map_coupledFinal one_pos N S

private theorem prob_eq_coupled {lam : ℝ} (h0 : 0 < lam) (N : ℕ) (A : Set State) :
    prob lam N A = Cp.commonMeasure.real ((mergeFinal lam N ∘ Cp.toClock lam) ⁻¹' A) := by
  rw [prob, show (finalLaw lam N : Measure State) = (final lam N).toMeasure from rfl,
    ← Cp.map_mergeFinal h0 N, map_measureReal_apply (measurable_coupledFinal lam N)
      MeasurableSet.of_discrete]

private theorem tendsto_real_coupled_event {A : ℕ → Set Cp.Space} {B : Set Cp.Space}
    (hmA : ∀ N, MeasurableSet (A N)) (hmB : MeasurableSet B)
    (hae : ∀ᵐ ω ∂Cp.commonMeasure, ∀ᶠ N in atTop, ω ∈ A N ↔ ω ∈ B) :
    Tendsto (fun N => Cp.commonMeasure.real (A N)) atTop (𝓝 (Cp.commonMeasure.real B)) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hmB hmA hae)

/-- Each critical final-PMF mass tends to the corresponding mass of the
common-space count. -/
theorem theorem2_ii_commonMass (i : ℕ) :
    Tendsto (fun N => prob 1 N {x | S x = i}) atTop
      (𝓝 (Cp.commonMeasure.real {ω | criticalCount ω = i})) := by
  simp_rw [prob_eq_coupled one_pos]
  apply tendsto_real_coupled_event
  · intro N
    exact MeasurableSet.of_discrete.preimage (measurable_coupledFinal 1 N)
  · exact measurableSet_eq_fun measurable_criticalCount measurable_const
  · filter_upwards [ae_survivor_critical] with ω hω
    exact hω.mono fun N h => by
      change (survivor 1 N ω = i) ↔ (criticalCount ω = i)
      rw [h]

/-- Theorem 2 (iii), supercritical convergence to zero in probability under the final PMF. -/
theorem theorem2_iii_proof (lam : ℝ) (h1 : 1 < lam) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => prob lam N {x | ε ≤ |(S x : ℝ)|}) atTop (𝓝 0) := by
  simp_rw [prob_eq_coupled (zero_lt_one.trans h1)]
  rw [← measureReal_empty (μ := Cp.commonMeasure)]
  apply tendsto_real_coupled_event
  · intro N
    exact MeasurableSet.of_discrete.preimage (measurable_coupledFinal lam N)
  · exact MeasurableSet.empty
  · filter_upwards [ae_survivor_supercritical h1] with ω hω
    filter_upwards [hω] with N hN
    change (ε ≤ |(survivor lam N ω : ℝ)|) ↔ False
    simpa [hN] using hε.not_ge

end ChaseEscape.Dn
