module

public import ChaseEscape.Limit.Sandwich
public import ChaseEscape.Prob.TailMoment
import ChaseEscape.Prob.LawLpTransfer
import ChaseEscape.Prob.LawLpNeg
import ChaseEscape.Limit.Identify
import ChaseEscape.Calc.GammaMoments
import ChaseEscape.Calc.Exp
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.Indicator

/-! The exceptional-event decomposition and moment bounds for the survivor count. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Asymptotics

namespace ChaseEscape.Thm.Em

/-- The survivor count with the two exceptional events removed. -/
noncomputable def goodSurvivor (lam : ℝ) (N : ℕ) : Cp.Space → ℕ :=
  (Dn.firstBad lam N ∪ Dn.earlyBad lam N)ᶜ.indicator (Dn.survivor lam N)

/-- The normalization used for the survivor bound in all three regimes. -/
noncomputable def scale (lam : ℝ) (N : ℕ) : ℝ := max 1 (Dn.dN lam N)

/-- The good-event survivor count is dominated by the shifted death count. -/
theorem ae_goodSurvivor_le_W {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ ω ∂Cp.commonMeasure, ∀ N, goodSurvivor lam N ω ≤ Dn.W lam N (Dn.hN N) ω := by
  classical
  filter_upwards [Dn.ae_sandwich h0] with ω hs N
  by_cases h : ω ∈ (Dn.firstBad lam N ∪ Dn.earlyBad lam N)ᶜ
  · rw [goodSurvivor, Set.indicator_of_mem h]
    exact (hs N).2 (fun hf => h (Or.inl hf)) (fun he => h (Or.inr he))
  · rw [goodSurvivor, Set.indicator_of_notMem h]
    exact Nat.zero_le _

private theorem W_le (lam : ℝ) (N : ℕ) (h : ℝ) (ω : Cp.Space) : Dn.W lam N h ω ≤ N := by
  classical
  simpa only [Dn.W, Finset.card_range] using
    Finset.card_filter_le (s := Finset.range N) (p := fun j => Cp.H j ω < Dn.threshold lam N h ω)

private theorem measurable_W (lam : ℝ) (N : ℕ) (h : ℝ) : Measurable (Dn.W lam N h) := by
  classical
  have hH (j : ℕ) : Measurable (Cp.H j) := (Y3.measurable_H j).comp measurable_fst
  have hG : Measurable (Cp.G N) := (Y3.measurable_H N).comp measurable_snd
  have hX : Measurable Cp.X := by unfold Cp.X; fun_prop
  have ht : Measurable (Dn.threshold lam N h) :=
    ((hH N).mul ((hX.div hG).pow_const lam)).mul measurable_const
  unfold Dn.W
  apply (measurable_of_countable (Finset.card : Finset ℕ → ℕ)).comp
  rw [measurable_finset_iff_measurable_set, measurable_set_iff]
  intro j
  simp only [Finset.mem_coe, Finset.mem_filter]
  exact measurable_const.and (measurableSet_setOfPred.mp (measurableSet_lt (hH j) ht))

private theorem W_tail_le_epoch {lam : ℝ} (h0 : 0 < lam) {N j : ℕ} (hj : 1 ≤ j)
    (hjN : j ≤ N) (h : ℝ) :
    Cp.commonMeasure.real {ω | j ≤ Dn.W lam N h ω} ≤
      clockMeasure.real {ω | rho N ω - h < sigma lam N (N - j + 1) ω} := by
  classical
  let E : Set ClockSpace := {ω | rho N ω - h < sigma lam N (N - j + 1) ω}
  have hE : MeasurableSet E :=
    measurableSet_lt ((K1.measurable_rho N).sub measurable_const) (K1.measurable_sigma lam N _)
  have he : Cp.commonMeasure.real (Cp.toClock lam ⁻¹' E) = clockMeasure.real E := by
    simp only [Measure.real, Cp.measure_clockEvent h0 hE]
  rw [← he]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [Dn.ae_sN_eq_W h0,
    (Cp.measurePreserving_toClock h0).quasiMeasurePreserving.ae (K1.ae_good lam N)] with ω hw hg
  intro hjW
  change j ≤ Dn.W lam N h ω at hjW
  rw [← hw N h] at hjW
  change rho N (Cp.toClock lam ω) - h < sigma lam N (N - j + 1) (Cp.toClock lam ω)
  by_contra! hle
  have hk : N - j + 1 ≤ N := by omega
  have hc : N - j + 1 ≤ sbar lam N (rho N (Cp.toClock lam ω) - h) (Cp.toClock lam ω) := by
    unfold sbar
    rw [← show (Finset.Icc 1 (N - j + 1)).card = N - j + 1 by simp]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hi2.trans hk⟩,
      ((K1.sigma_strictMonoOn h0 N hg.death_pos).monotoneOn
        (hi2.trans hk) hk hi2).trans hle⟩
  unfold sN at hjW
  omega

private theorem hN_bounds (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ Dn.hN N ∧ Dn.hN N ≤ 1 / Real.log 2 := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨div_nonneg zero_le_one (Real.log_nonneg hNr), ?_⟩
  rcases eq_or_lt_of_le hN with h | h
  · subst N
    simp [Dn.hN, le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  · have h2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
    exact one_div_le_one_div_of_le (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) h2)

private theorem W_tail {lam : ℝ} (h0 : 0 < lam) {m : ℕ} (hm : 1 ≤ m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) (x : ℝ), 1 ≤ x →
      Cp.commonMeasure.real {ω | x < (Dn.W lam N (Dn.hN N) ω : ℝ) / scale lam N} ≤
        K * x ^ (-(m : ℝ)) := by
  let A := Real.exp ((m : ℝ) * lam * (1 / Real.log 2)) *
    Real.Gamma (1 + (m : ℝ) * lam)
  let K := A * (2 : ℝ) ^ m + ((2 * m : ℕ) : ℝ) ^ m
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK, fun N x hx => ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hs : 1 ≤ scale lam N := le_max_left _ _
  have hs0 : 0 < scale lam N := zero_lt_one.trans_le hs
  have hxd : x ≤ x * scale lam N := le_mul_of_one_le_right hx0.le hs
  let j := ⌊x * scale lam N⌋₊ + 1
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hxj : x * scale lam N < (j : ℝ) := by
    simpa [j] using Nat.lt_floor_add_one (x * scale lam N)
  have hsub : {ω | x < (Dn.W lam N (Dn.hN N) ω : ℝ) / scale lam N} ⊆
      {ω | j ≤ Dn.W lam N (Dn.hN N) ω} := by
    intro ω hω
    change x < (Dn.W lam N (Dn.hN N) ω : ℝ) / scale lam N at hω
    exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr ((lt_div_iff₀ hs0).mp hω))
  by_cases hjN : j ≤ N
  · by_cases hmj : 2 * m ≤ j
    · have hNr : (0 : ℝ) < N := by exact_mod_cast (hj.trans hjN)
      have hjr : (0 : ℝ) < j := by exact_mod_cast hj
      have hh := hN_bounds N (hj.trans hjN)
      have hexp : Real.exp ((m : ℝ) * lam * Dn.hN N) ≤
          Real.exp ((m : ℝ) * lam * (1 / Real.log 2)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh.2 (by positivity))
      have hratio : 2 * Dn.dN lam N / j ≤ 2 / x := by
        apply (div_le_div_iff₀ hjr hx0).2
        have hd := mul_le_mul_of_nonneg_left (le_max_right 1 (Dn.dN lam N)) hx0.le
        change x * Dn.dN lam N ≤ x * scale lam N at hd
        linarith only [hd, hxj]
      calc
        _ ≤ clockMeasure.real {ω | rho N ω - Dn.hN N < sigma lam N (N - j + 1) ω} :=
          (measureReal_mono hsub).trans (W_tail_le_epoch h0 hj hjN _)
        _ ≤ Real.exp ((m : ℝ) * lam * Dn.hN N) * Real.Gamma (1 + (m : ℝ) * lam) *
            (N : ℝ) ^ (-((m : ℝ) * lam)) * (2 * (N : ℝ) / j) ^ m :=
          A1.measure_death_block_gt lam h0 hm hmj hjN (hj.trans hjN) _ hh.1
        _ ≤ A * ((N : ℝ) ^ (-((m : ℝ) * lam)) * (2 * (N : ℝ) / j) ^ m) := by
          have ha : Real.exp ((m : ℝ) * lam * Dn.hN N) *
              Real.Gamma (1 + (m : ℝ) * lam) ≤ A :=
            mul_le_mul_of_nonneg_right hexp (Real.Gamma_pos_of_pos (by positivity)).le
          rw [mul_assoc (Real.exp _ * Real.Gamma _)]
          exact mul_le_mul_of_nonneg_right ha (by positivity)
        _ = A * (2 * Dn.dN lam N / j) ^ m := by
          congr 1
          rw [show -((m : ℝ) * lam) = -lam * (m : ℝ) by ring, Real.rpow_mul hNr.le,
            Real.rpow_natCast, ← mul_pow]
          congr 1
          rw [Dn.dN, sub_eq_add_neg, Real.rpow_add hNr, Real.rpow_one]
          ring
        _ ≤ K * x ^ (-(m : ℝ)) := by
          calc
            _ ≤ A * (2 / x) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (mul_nonneg (by norm_num)
                (Real.rpow_nonneg hNr.le _)) hjr.le) hratio _) hA
            _ = (A * (2 : ℝ) ^ m) * x ^ (-(m : ℝ)) := by
              simp only [Real.rpow_neg hx0.le, Real.rpow_natCast, div_eq_mul_inv]
              ring
            _ ≤ _ := by
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx0.le _)
              exact le_add_of_nonneg_right (by positivity)
    · have hxsmall : x ≤ ((2 * m : ℕ) : ℝ) := by
        have hj' : j ≤ 2 * m := by omega
        exact hxd.trans (hxj.le.trans (Nat.cast_le.mpr hj'))
      calc
        _ ≤ 1 := measureReal_le_one
        _ = x ^ m * x ^ (-(m : ℝ)) := by
          rw [Real.rpow_neg hx0.le, Real.rpow_natCast, mul_inv_cancel₀ (by positivity)]
        _ ≤ K * x ^ (-(m : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx0.le _)
          exact (pow_le_pow_left₀ hx0.le hxsmall _).trans (le_add_of_nonneg_left (by positivity))
  · have he : {ω | j ≤ Dn.W lam N (Dn.hN N) ω} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω hω => hjN (hω.trans (W_le lam N _ ω))
    rw [he] at hsub
    rw [Set.subset_empty_iff.mp hsub, measureReal_empty]
    positivity

/-- All positive moments of the normalized shifted death count are uniformly bounded. -/
theorem uniform_W_moments {lam r : ℝ} (h0 : 0 < lam) (hr : 0 < r) :
    ∃ C : ℝ, ∀ N : ℕ,
      Integrable (fun ω => ((Dn.W lam N (Dn.hN N) ω : ℝ) / scale lam N) ^ r) Cp.commonMeasure ∧
      (∫ ω, ((Dn.W lam N (Dn.hN N) ω : ℝ) / scale lam N) ^ r ∂Cp.commonMeasure) ≤ C := by
  obtain ⟨m, hm⟩ := exists_nat_gt r
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt (by exact_mod_cast hr.trans hm)
  obtain ⟨K, hK, ht⟩ := W_tail h0 hm1
  refine ⟨TailMoment.momentConstant K (m : ℝ) r, fun N => ?_⟩
  have hM : Measurable (fun ω => (Dn.W lam N (Dn.hN N) ω : ℝ) / scale lam N) :=
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_W lam N _)).div_const _
  exact TailMoment.integrable_and_integral_le Cp.commonMeasure hM.aemeasurable
    (Eventually.of_forall fun ω => div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (le_max_left _ _)))
    hK hr hm (ht N)

private theorem measurable_crossing (lam : ℝ) (N k : ℕ) :
    MeasurableSet (A2.crossing lam N k) :=
  measurableSet_lt (K1.measurable_rho k) (K1.measurable_sigma lam N k)

private theorem measurable_earlyCrossings (lam : ℝ) (N : ℕ) :
    MeasurableSet (Est.earlyCrossingsFrom lam N 2) := by
  unfold Est.earlyCrossingsFrom A2.earlyCrossing
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    (measurable_crossing lam N k).inter
      (measurableSet_le measurable_const ((K1.measurable_rho N).sub (K1.measurable_rho k)))

private theorem measurable_finalState (lam : ℝ) (N : ℕ) :
    Measurable (mergeFinal lam N ∘ Cp.toClock lam) :=
  (K1.measurable_mergeFinal lam N).comp (Cp.measurable_toClock lam)

private theorem measurable_survivor (lam : ℝ) (N : ℕ) : Measurable (Dn.survivor lam N) :=
  (measurable_of_countable S).comp (measurable_finalState lam N)

private theorem survivor_le (lam : ℝ) (N : ℕ) (ω : Cp.Space) : Dn.survivor lam N ω ≤ N := by
  obtain ⟨_, _, _, h, _⟩ := K2.augmentedPath_invariant lam N (2 * N) (Cp.toClock lam ω)
  unfold Dn.survivor mergeFinal
  rw [← K2.augmentedPath_state, h]
  exact Nat.sub_le _ _

private theorem survivor_eq_on_firstBad {lam : ℝ} {N : ℕ} (hN : 1 ≤ N) {ω : Cp.Space}
    (hω : ω ∈ Dn.firstBad lam N) : Dn.survivor lam N ω = N := by
  let w := Cp.toClock lam ω
  have hc : rho 1 w < sigma lam N 1 w := hω
  have hstep : K2.augmentedPath lam N 1 w = ((N, 0, 2), 0, 1) := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, K2.augmentedPath_succ]
    change mergeStep lam N w ((N, 1, 1), 0, 0) = _
    simp [mergeStep, show N ≠ 0 by omega, hc.not_gt]
  have habs : K2.Absorbed (mergePath lam N 1 w) := by
    rw [← K2.augmentedPath_state, hstep]
    exact Or.inr rfl
  change S (mergePath lam N (2 * N) w) = N
  rw [← K2.augmentedPath_state, K2.augmentedPath_eq_of_absorbed (by omega) habs, hstep]
  rfl

private theorem measureReal_firstBad {lam : ℝ} (h0 : 0 < lam) {N : ℕ} (hN : 1 ≤ N) :
    Cp.commonMeasure.real (Dn.firstBad lam N) = 1 / (1 + lam * N) := by
  have hc : 0 < lam * (N : ℝ) := mul_pos h0 (by exact_mod_cast hN)
  have hr : HasLaw (rho 1) (expMeasure 1) clockMeasure := by
    have he : rho 1 = K1.coordinate (1, 0) := by
      funext ω
      simp [rho, K1.coordinate]
    rw [he]
    exact K1.hasLaw_coordinate _
  have hd : HasLaw (sigma lam N 1) (expMeasure (lam * N)) clockMeasure := by
    have he : sigma lam N 1 = (fun x : ℝ => x / (lam * N)) ∘ K1.coordinate (0, N - 1) := by
      funext ω
      rw [K1.sigma_succ lam (j := 0) (by omega) ω, K1.sigma_zero]
      have hN' : N - 1 + 1 = N := by omega
      simp only [zero_add, Function.comp_apply, K1.coordinate, ite_true]
      rw [← Nat.cast_add_one, hN']
    rw [he]
    exact (show HasLaw (fun x : ℝ => x / (lam * N)) (expMeasure (lam * N)) (expMeasure 1) from
      ⟨by fun_prop, Exp.expMeasure_one_map_div hc⟩).comp (K1.hasLaw_coordinate _)
  have hm := Cp.measure_clockEvent h0 (measurable_crossing lam N 1)
  unfold Dn.firstBad Measure.real
  rw [hm]
  exact Exp.indepFun_real_lt one_pos hc (A1.indepFun_sigma_rho lam N 1 1).symm hr hd

/-- The survivor moment splits into the first crossing, the good-event moment, and an
error bounded by the probability of the remaining early crossings times the maximal count power. -/
theorem moment_decomposition {lam : ℝ} (h0 : 0 < lam) :
    ∃ C > 0, ∀ (N : ℕ), 1 ≤ N → ∀ (p : ℝ), 0 < p → ∃ ε : ℝ,
      0 ≤ ε ∧ ε ≤ C * (N : ℝ) ^ (p - 2) ∧
      expect lam N (fun x => (S x : ℝ) ^ p) =
        (N : ℝ) ^ p / (1 + lam * N) +
          (∫ ω, (goodSurvivor lam N ω : ℝ) ^ p ∂Cp.commonMeasure) + ε := by
  obtain ⟨C, hC, hbound⟩ := Est.lemma3_1_proof lam h0
  refine ⟨C, hC, fun N hN p hp => ?_⟩
  let F := Dn.firstBad lam N
  let B := Dn.earlyBad lam N
  let g : Cp.Space → ℝ := fun ω => (Dn.survivor lam N ω : ℝ) ^ p
  have hF : MeasurableSet F := (measurable_crossing lam N 1).preimage (Cp.measurable_toClock lam)
  have hB : MeasurableSet B := (measurable_earlyCrossings lam N).preimage (Cp.measurable_toClock lam)
  have hg0 (ω) : 0 ≤ g ω := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hgN (ω) : g ω ≤ (N : ℝ) ^ p :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (survivor_le lam N ω)) hp.le
  have hg : Integrable g Cp.commonMeasure := by
    refine (integrable_const ((N : ℝ) ^ p)).mono' ?_ (Eventually.of_forall fun ω => ?_)
    · exact ((measurable_of_countable (fun n : ℕ => (n : ℝ) ^ p)).comp
        (measurable_survivor lam N)).aestronglyMeasurable
    · simpa only [Real.norm_eq_abs, abs_of_nonneg (hg0 ω)] using hgN ω
  have hBprob : Cp.commonMeasure.real B ≤ C / (N : ℝ) ^ 2 := by
    unfold B Dn.earlyBad Measure.real
    rw [Cp.measure_clockEvent h0 (measurable_earlyCrossings lam N)]
    change clockMeasure.real (Est.earlyCrossingsFrom lam N 2) ≤ _
    rw [← measureReal_congr (Est.earlyCrossingsFrom_two_ae lam h0 N)]
    exact hbound N hN
  let E := B \ F
  have hE : MeasurableSet E := hB.diff hF
  refine ⟨∫ ω in E, g ω ∂Cp.commonMeasure, integral_nonneg hg0, ?_, ?_⟩
  · have hmeasure : Cp.commonMeasure.real E ≤ C / (N : ℝ) ^ 2 :=
      (measureReal_mono Set.sdiff_subset).trans hBprob
    calc
      _ ≤ ∫ _ in E, (N : ℝ) ^ p ∂Cp.commonMeasure :=
        integral_mono hg.integrableOn (integrable_const _) hgN
      _ = Cp.commonMeasure.real E * (N : ℝ) ^ p := by
        rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
      _ ≤ (C / (N : ℝ) ^ 2) * (N : ℝ) ^ p :=
        mul_le_mul_of_nonneg_right hmeasure (by positivity)
      _ = _ := by
        have hn : (0 : ℝ) < N := by exact_mod_cast hN
        rw [sub_eq_add_neg, Real.rpow_add hn, Real.rpow_neg hn.le,
          Real.rpow_two, div_eq_mul_inv]
        ring
  · have hmap : expect lam N (fun x => (S x : ℝ) ^ p) = ∫ ω, g ω ∂Cp.commonMeasure := by
      unfold expect
      change (∫ x, (S x : ℝ) ^ p ∂(final lam N).toMeasure) = _
      rw [← Cp.map_mergeFinal h0 N, integral_map (measurable_finalState lam N).aemeasurable
        (measurable_of_countable (fun x : State => (S x : ℝ) ^ p)).aestronglyMeasurable]
      rfl
    have hfirst : (∫ ω in F, g ω ∂Cp.commonMeasure) = (N : ℝ) ^ p / (1 + lam * N) := by
      rw [setIntegral_congr_fun hF (g := fun _ => (N : ℝ) ^ p)
        (fun ω hω => by dsimp [g]; rw [survivor_eq_on_firstBad hN hω]),
        integral_const, measureReal_restrict_apply_univ, smul_eq_mul, measureReal_firstBad h0 hN]
      ring
    let G := (F ∪ B)ᶜ
    have hG : MeasurableSet G := (hF.union hB).compl
    have hgood : (∫ ω, (goodSurvivor lam N ω : ℝ) ^ p ∂Cp.commonMeasure) =
        ∫ ω in G, g ω ∂Cp.commonMeasure := by
      rw [← integral_indicator hG]
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => by
        change ((G.indicator (Dn.survivor lam N) ω : ℕ) : ℝ) ^ p = G.indicator g ω
        by_cases h : ω ∈ G
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h,
            Nat.cast_zero, Real.zero_rpow hp.ne']
    have hsplit : (∫ ω in F ∪ B, g ω ∂Cp.commonMeasure) =
        (∫ ω in F, g ω ∂Cp.commonMeasure) + ∫ ω in E, g ω ∂Cp.commonMeasure := by
      have heq : F ∪ B = F ∪ E := by
        ext ω
        by_cases h : ω ∈ F <;> simp [E, h]
      rw [heq, setIntegral_union Set.disjoint_sdiff_right hE hg.integrableOn hg.integrableOn]
    rw [hmap, hgood, ← integral_add_compl (hF.union hB) hg, hsplit, hfirst]
    change _ + _ + (∫ ω in G, g ω ∂Cp.commonMeasure) = _
    ring

private theorem ae_earlyBad_absent {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ ω ∂Cp.commonMeasure, ∀ᶠ N in atTop, ω ∉ Dn.earlyBad lam N := by
  obtain ⟨C, hC, hbound⟩ := Est.lemma3_1_proof lam h0
  have hs : Summable (fun n : ℕ => C * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left C
  have hb (n : ℕ) : Cp.commonMeasure (Dn.earlyBad lam (n + 1)) ≤
      ENNReal.ofReal (C * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    rw [Dn.earlyBad, Cp.measure_clockEvent h0 (measurable_earlyCrossings lam _),
      ← ofReal_measureReal (μ := clockMeasure)]
    apply ENNReal.ofReal_le_ofReal
    rw [← measureReal_congr (Est.earlyCrossingsFrom_two_ae lam h0 (n + 1)), mul_one_div]
    exact hbound _ (Nat.succ_pos n)
  have he := ae_eventually_notMem
    (ne_top_of_le_ne_top (((summable_nat_add_iff 1).mpr hs).tsum_ofReal_lt_top).ne
      (ENNReal.tsum_le_tsum hb))
  filter_upwards [he] with ω hω
  obtain ⟨M, hM⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨M + 1, fun N hN => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  exact hM n (by omega)

private theorem scale_eq_dN {lam : ℝ} (h1 : lam < 1) {N : ℕ} (hN : 1 ≤ N) :
    scale lam N = Dn.dN lam N :=
  max_eq_right (Real.one_le_rpow (by exact_mod_cast hN) (sub_nonneg.mpr h1.le))

private theorem measurable_good (lam : ℝ) (N : ℕ) : Measurable (goodSurvivor lam N) :=
  (measurable_survivor lam N).indicator
    (((measurable_crossing lam N 1).preimage (Cp.measurable_toClock lam)).union
      ((measurable_earlyCrossings lam N).preimage (Cp.measurable_toClock lam))).compl

private theorem ae_good_subcritical {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∀ᵐ ω ∂Cp.commonMeasure,
      Tendsto (fun N => (goodSurvivor lam N ω : ℝ) / Dn.dN lam N) atTop (𝓝 (Cp.X ω ^ lam)) := by
  filter_upwards [Dn.ae_survivor_subcritical h0 h1, ae_earlyBad_absent h0] with ω hs hb
  have hinfty : Tendsto (fun N : ℕ => (N : ℝ) ^ lam) atTop atTop :=
    (tendsto_rpow_atTop h0).comp tendsto_natCast_atTop_atTop
  refine hs.congr' ?_
  filter_upwards [hb, eventually_ge_atTop (1 : ℕ),
    hs.eventually (gt_mem_nhds (lt_add_one (Cp.X ω ^ lam))),
    hinfty.eventually (eventually_ge_atTop (Cp.X ω ^ lam + 1))] with N hb hN hs hi
  have hf : ω ∉ Dn.firstBad lam N := by
    intro hf
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    have he : (N : ℝ) ^ lam = (N : ℝ) / Dn.dN lam N := by
      unfold Dn.dN
      rw [show lam = 1 - (1 - lam) by ring, Real.rpow_sub hn, Real.rpow_one]
      congr 2
      ring
    rw [survivor_eq_on_firstBad hN hf, ← he] at hs
    exact hs.not_ge hi
  rw [goodSurvivor, Set.indicator_of_mem (show ω ∈ (Dn.firstBad lam N ∪ Dn.earlyBad lam N)ᶜ
    from fun h => h.elim hf hb)]

private theorem hasLaw_limit (lam : ℝ) :
    HasLaw (fun ω => Cp.X ω ^ lam) (powExpLaw lam : Measure ℝ) Cp.commonMeasure := by
  apply Identify.hasLaw_rpow _ lam
  have h : HasLaw (fun ω => (Cp.B ω, Cp.X ω)) ((expMeasure 1).prod (expMeasure 1))
      Cp.commonMeasure := ⟨by unfold Cp.B Cp.X; fun_prop, Cp.map_initial⟩
  let _ := isProbabilityMeasure_expMeasure (r := 1) one_pos
  exact (show HasLaw (Prod.snd : ℝ × ℝ → ℝ) (expOne : Measure ℝ)
    ((expMeasure 1).prod (expMeasure 1)) from
    ⟨measurable_snd.aemeasurable, by
      change Measure.map Prod.snd _ = expMeasure 1
      rw [Measure.map_snd_prod, measure_univ, one_smul]⟩).fun_comp h

private theorem good_moment_limit {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {p : ℝ} (hp : 0 < p) :
    Tendsto (fun N => ∫ ω, ((goodSurvivor lam N ω : ℝ) / Dn.dN lam N) ^ p ∂Cp.commonMeasure)
      atTop (𝓝 (Real.Gamma (1 + p * lam))) := by
  let Y : ℕ → Cp.Space → ℝ := fun N ω => (goodSurvivor lam N ω : ℝ) / Dn.dN lam N
  let r := p + 1
  let P : ProbabilityMeasure Cp.Space := ⟨Cp.commonMeasure, inferInstance⟩
  have hr : 0 < r := by dsimp [r]; linarith
  have hY (N : ℕ) : Measurable (Y N) :=
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_good lam N)).div_const _
  have hY0 (N : ℕ) (ω : Cp.Space) : 0 ≤ Y N ω :=
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hM : ∃ C : ℝ, ∀ N, Integrable (fun ω => |Y N ω| ^ r) Cp.commonMeasure ∧
      (∫ ω, |Y N ω| ^ r ∂Cp.commonMeasure) ≤ C := by
    obtain ⟨C, hC⟩ := uniform_W_moments h0 hr
    refine ⟨max C 0, fun N => ?_⟩
    cases N with
    | zero =>
      have hz : Y 0 = 0 := by
        ext ω
        change (goodSurvivor lam 0 ω : ℝ) / Dn.dN lam 0 = 0
        simp [Dn.dN, Real.zero_rpow (sub_pos.mpr h1).ne']
      simp [hz, Real.zero_rpow hr.ne']
    | succ N =>
      have hdom : ∀ᵐ ω ∂Cp.commonMeasure,
          |Y (N + 1) ω| ^ r ≤
            ((Dn.W lam (N + 1) (Dn.hN (N + 1)) ω : ℝ) / scale lam (N + 1)) ^ r := by
        filter_upwards [ae_goodSurvivor_le_W h0] with ω hw
        rw [abs_of_nonneg (hY0 _ _)]
        apply Real.rpow_le_rpow (hY0 _ _) _ hr.le
        rw [scale_eq_dN h1 (Nat.succ_pos N)]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hw _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hi := (hC (N + 1)).1.mono'
        (((hY (N + 1)).abs.pow_const r).aestronglyMeasurable)
        (hdom.mono fun ω hω => by
          rwa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)])
      exact ⟨hi, (integral_mono_ae hi (hC _).1 hdom).trans ((hC _).2.trans (le_max_left _ _))⟩
  have hL := hasLaw_limit lam
  have hpL : -1 < p * lam := neg_lt_zero.mpr one_pos |>.trans_le (mul_nonneg hp.le h0.le)
  have hrL : -1 < r * lam := neg_lt_zero.mpr one_pos |>.trans_le (mul_nonneg hr.le h0.le)
  have hLp := convInLp_of_tendsto_ae_of_limit_moment (μs := fun N => P.map (Y N))
    hp (show p < r by dsimp [r]; linarith) (fun N => (hY N).aemeasurable)
    hL.aemeasurable (fun N => (ProbabilityMeasure.toMeasure_map P).symm)
    hL.map_eq (fun N => (hM.choose_spec N).1)
    ⟨hM.choose, fun N => (hM.choose_spec N).2⟩
    (GammaMoments.integrable_powExpLaw_rpow hrL) (ae_good_subcritical h0 h1)
  have ht := hLp.2.2.2
  rw [GammaMoments.integral_powExpLaw_rpow hpL] at ht
  refine ht.congr (fun N => ?_)
  change (∫ x, |x| ^ p ∂Cp.commonMeasure.map (Y N)) =
    ∫ ω, Y N ω ^ p ∂Cp.commonMeasure
  rw [integral_map (hY N).aemeasurable (by fun_prop : AEStronglyMeasurable
      (fun x : ℝ => |x| ^ p) (Cp.commonMeasure.map (Y N)))]
  exact integral_congr_ae (Eventually.of_forall fun ω => by
    change |Y N ω| ^ p = Y N ω ^ p
    rw [abs_of_nonneg (hY0 N ω)])

private theorem nat_rpow_tendsto {a : ℝ} (ha : a ≤ 0) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop (𝓝 (if a = 0 then 1 else 0)) := by
  rcases ha.eq_or_lt with he | hl
  · subst a
    simp
  · have hh := (tendsto_rpow_neg_atTop (neg_pos.mpr hl)).comp tendsto_natCast_atTop_atTop
    simpa [hl.ne, Function.comp_def] using hh

private theorem scaled_moment_limit {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hexp : p * lam - 1 - q ≤ 0) :
    Tendsto (fun N => expect lam N (fun x => ((S x : ℝ) / Dn.dN lam N) ^ p) / (N : ℝ) ^ q)
      atTop (𝓝 ((if p * lam - 1 - q = 0 then 1 / lam else 0) +
        (if q = 0 then Real.Gamma (1 + p * lam) else 0))) := by
  let M := fun N => expect lam N (fun x => ((S x : ℝ) / Dn.dN lam N) ^ p) / (N : ℝ) ^ q
  let F := fun N : ℕ => (N : ℝ) ^ (p * lam - 1 - q) / (lam + (N : ℝ)⁻¹)
  let G := fun N : ℕ =>
    (∫ ω, ((goodSurvivor lam N ω : ℝ) / Dn.dN lam N) ^ p ∂Cp.commonMeasure) *
      (N : ℝ) ^ (-q)
  let E := fun N => M N - (F N + G N)
  have heq : ∀ᶠ N in atTop, M N = F N + G N + E N :=
    Eventually.of_forall fun N => by dsimp [E]; ring
  obtain ⟨C, hC, hdec⟩ := moment_decomposition h0
  have he : ∀ᶠ N in atTop, 0 ≤ E N ∧ E N ≤ C * (N : ℝ) ^ (p * lam - 2 - q) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    let n : ℝ := N
    let a := (1 - lam) * p + q
    obtain ⟨ε, hε, hb, hd⟩ := hdec N hN p hp
    have hden : Dn.dN lam N ^ p = n ^ ((1 - lam) * p) := by
      exact (Real.rpow_mul hn.le _ _).symm
    have hD : Dn.dN lam N ^ p * n ^ q = n ^ a := by
      rw [hden, ← Real.rpow_add hn]
    have hF : (n ^ p / (1 + lam * n)) / n ^ a = F N := by
      change n ^ p / (1 + lam * n) / n ^ a = n ^ (p * lam - 1 - q) / (lam + n⁻¹)
      have hfactor : 1 + lam * n = (lam + n⁻¹) * n := by
        rw [add_mul, inv_mul_cancel₀ hn.ne', add_comm]
      have hprod : n * n ^ a = n ^ (1 + a) := by
        simpa only [Real.rpow_one] using (Real.rpow_add (x := n) hn 1 a).symm
      calc
        _ = (n ^ p / (n * n ^ a)) / (lam + n⁻¹) := by
          rw [hfactor]
          simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
        _ = _ := by
          rw [hprod, ← Real.rpow_sub hn]
          congr 2
          dsimp [a]
          ring
    have hpow (k : ℕ) : ((k : ℝ) / Dn.dN lam N) ^ p = (k : ℝ) ^ p / Dn.dN lam N ^ p :=
      Real.div_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hn.le _) _
    have hG : (∫ ω, (goodSurvivor lam N ω : ℝ) ^ p ∂Cp.commonMeasure) / n ^ a = G N := by
      unfold G
      simp_rw [hpow, integral_div]
      rw [Real.rpow_neg hn.le, ← div_eq_mul_inv, div_div, hD]
    have hM : M N = expect lam N (fun x => (S x : ℝ) ^ p) / n ^ a := by
      unfold M expect
      simp_rw [hpow, integral_div]
      rw [div_div]
      congr 1
    have hE : E N = ε / n ^ a := by
      dsimp only [E]
      rw [hM, hd, add_div, add_div, hF, hG]
      ring
    rw [hE]
    refine ⟨div_nonneg hε (Real.rpow_nonneg hn.le _), ?_⟩
    calc
      _ ≤ C * n ^ (p - 2) / n ^ a :=
        div_le_div_of_nonneg_right hb (Real.rpow_nonneg hn.le _)
      _ = _ := by
        rw [mul_div_assoc, ← Real.rpow_sub hn]
        congr 2
        dsimp [a]
        ring
  have htE : Tendsto E atTop (𝓝 0) := by
    have hneg : p * lam - 2 - q < 0 := by linarith
    have ht := (tendsto_rpow_neg_atTop (neg_pos.mpr hneg)).comp tendsto_natCast_atTop_atTop
    have ht' : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (p * lam - 2 - q)) atTop (𝓝 0) := by
      simpa using ht.const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
      (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)
  have htF : Tendsto F atTop (𝓝 (if p * lam - 1 - q = 0 then 1 / lam else 0)) := by
    have hconst : Tendsto (fun _ : ℕ => lam) atTop (𝓝 lam) := tendsto_const_nhds
    have hden : Tendsto (fun N : ℕ => lam + (N : ℝ)⁻¹) atTop (𝓝 lam) := by
      simpa only [add_zero, Function.comp_def] using hconst.add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have ht : Tendsto F atTop (𝓝 ((if p * lam - 1 - q = 0 then 1 else 0) / lam)) :=
      (nat_rpow_tendsto hexp).div hden h0.ne'
    by_cases h : p * lam - 1 - q = 0 <;> simpa only [h, ite_true, ite_false, zero_div] using ht
  have htG : Tendsto G atTop (𝓝 (if q = 0 then Real.Gamma (1 + p * lam) else 0)) := by
    have ht := (good_moment_limit h0 h1 hp).mul (nat_rpow_tendsto (neg_nonpos.mpr hq))
    simpa [G, mul_ite] using ht
  simpa [M] using ((htF.add htG).add htE).congr' (heq.mono fun _ h => h.symm)

private theorem scaled_moment_below {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {p : ℝ} (hp : 0 < p) (hpa : p < 1 / lam) :
    Tendsto (fun N => expect lam N (fun x => ((S x : ℝ) / Dn.dN lam N) ^ p))
      atTop (𝓝 (Real.Gamma (1 + p * lam))) := by
  have he : p * lam - 1 < 0 := sub_neg.mpr ((lt_div_iff₀ h0).mp hpa)
  simpa [he.ne] using scaled_moment_limit h0 h1 hp (q := 0) le_rfl (by simpa using he.le)

private theorem map_survivor {lam : ℝ} (h0 : 0 < lam) (N : ℕ) :
    Cp.commonMeasure.map (fun ω => (Dn.survivor lam N ω : ℝ) / Dn.dN lam N) =
      (lawOf lam N (fun x => (S x : ℝ) / Dn.dN lam N) : Measure ℝ) := by
  let f : State → ℝ := fun x => (S x : ℝ) / Dn.dN lam N
  change Cp.commonMeasure.map (f ∘ mergeFinal lam N ∘ Cp.toClock lam) = _
  rw [← Measure.map_map (measurable_of_countable f) (measurable_finalState lam N),
    Cp.map_mergeFinal h0 N]
  rfl

private theorem abs_moment_lawOf (lam : ℝ) (N : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (∫ x, |x| ^ p ∂(lawOf lam N (fun x => (S x : ℝ) / Dn.dN lam N) : Measure ℝ)) =
      expect lam N (fun x => ((S x : ℝ) / Dn.dN lam N) ^ p) := by
  unfold lawOf expect
  rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_of_countable _).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => |x| ^ p) _)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    change |(S x : ℝ) / Dn.dN lam N| ^ p = _
    have hn : 0 ≤ (S x : ℝ) / Dn.dN lam N :=
      div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [abs_of_nonneg hn])

end ChaseEscape.Thm.Em

namespace ChaseEscape.Thm

open Em

/-- The subcritical survivor law converges in every order strictly below the threshold. -/
theorem theorem5_i_lp_proof (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (p : ℝ) (hp1 : 1 ≤ p)
    (hp : p < 1 / lam) :
    ConvInLp p (fun N => lawOf lam N fun x => (S x : ℝ) / (N : ℝ) ^ (1 - lam))
      (powExpLaw lam) := by
  obtain ⟨r, hpr, hra⟩ := exists_between hp
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hr0 := hp0.trans hpr
  let Y : ℕ → Cp.Space → ℝ := fun N ω => (Dn.survivor lam N ω : ℝ) / Dn.dN lam N
  have hY (N : ℕ) : Measurable (Y N) :=
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_survivor lam N)).div_const _
  have hYr (N : ℕ) : Integrable (fun ω => |Y N ω| ^ r) Cp.commonMeasure := by
    refine (integrable_const (((N : ℝ) / Dn.dN lam N) ^ r)).mono'
      ((hY N).abs.pow_const r).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have hd := Real.rpow_nonneg (Nat.cast_nonneg N) (1 - lam)
    have hy : 0 ≤ Y N ω := div_nonneg (Nat.cast_nonneg _) hd
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg hy]
    exact Real.rpow_le_rpow hy
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (survivor_le lam N ω)) hd) hr0.le
  obtain ⟨C, hC⟩ := (scaled_moment_below h0 h1 hr0 hra).bddAbove_range
  have hYrBound : ∃ B : ℝ, ∀ N, (∫ ω, |Y N ω| ^ r ∂Cp.commonMeasure) ≤ B := by
    refine ⟨C, fun N => ?_⟩
    rw [← integral_map (hY N).aemeasurable (by fun_prop : AEStronglyMeasurable
      (fun x : ℝ => |x| ^ r) (Cp.commonMeasure.map (Y N))), map_survivor h0 N, abs_moment_lawOf lam N hr0.le]
    exact hC ⟨N, rfl⟩
  have hZ := hasLaw_limit lam
  exact convInLp_of_tendsto_ae_of_limit_moment hp0 hpr (fun N => (hY N).aemeasurable)
    hZ.aemeasurable (map_survivor h0) hZ.map_eq hYr hYrBound
    (GammaMoments.integrable_powExpLaw_rpow ((neg_lt_zero.mpr one_pos).trans_le
      (mul_nonneg hr0.le h0.le))) (Dn.ae_survivor_subcritical h0 h1)

/-- The subcritical survivor mean is asymptotic to the scale times the limit mean. -/
theorem theorem5_i_mean_proof (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    (fun N => expect lam N fun x => (S x : ℝ)) ~[atTop]
      fun N => (N : ℝ) ^ (1 - lam) * Real.Gamma (lam + 1) := by
  have hΓ := Real.Gamma_pos_of_pos (show 0 < lam + 1 by positivity)
  have he : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 - lam) * Real.Gamma (lam + 1) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact mul_ne_zero (Real.rpow_pos_of_pos (by exact_mod_cast hN) _).ne' hΓ.ne'
  apply (Asymptotics.isEquivalent_iff_tendsto_one he).2
  have ht := scaled_moment_below h0 h1 (p := 1) one_pos ((lt_div_iff₀ h0).2 (by simpa))
  have ht' := ht.div_const (Real.Gamma (lam + 1))
  rw [one_mul, add_comm 1 lam, div_self hΓ.ne'] at ht'
  refine ht'.congr (fun N => ?_)
  simp only [Pi.div_apply, Real.rpow_one, Dn.dN, expect, integral_div, div_div]

/-- At the subcritical moment threshold the normalized moment has an extra first-crossing term. -/
theorem theorem5_i_moment_crit_proof (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    Tendsto (fun N => expect lam N fun x => ((S x : ℝ) / (N : ℝ) ^ (1 - lam)) ^ (1 / lam))
      atTop (𝓝 (1 + 1 / lam)) := by
  have hp := one_div_pos.mpr h0
  have hh : (1 / lam) * lam = 1 := by rw [one_div, inv_mul_cancel₀ h0.ne']
  have hΓ : Real.Gamma 2 = 1 := by simp
  have ht := scaled_moment_limit h0 h1 hp (q := 0) le_rfl (by rw [hh]; norm_num)
  simpa only [Dn.dN, Real.rpow_zero, div_one, hh, sub_self, ite_true, one_add_one_eq_two,
    hΓ, add_comm (1 / lam) 1] using ht

/-- The normalized survivor laws fail to converge in the threshold order. -/
theorem theorem5_i_not_lp_proof (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    ¬ ConvInLp (1 / lam) (fun N => lawOf lam N fun x => (S x : ℝ) / (N : ℝ) ^ (1 - lam))
      (powExpLaw lam) := by
  let Ls := fun N => lawOf lam N fun x => (S x : ℝ) / Dn.dN lam N
  have hd : ConvInDist Ls (powExpLaw lam) := by
    have he := Dn.theorem2_i_commonLaw lam h0 h1
    rw [show ProbabilityMeasure.map (⟨Cp.commonMeasure, inferInstance⟩ : ProbabilityMeasure Cp.Space)
      (fun ω => Cp.X ω ^ lam) = powExpLaw lam from
        ProbabilityMeasure.toMeasure_injective (hasLaw_limit lam).map_eq] at he
    exact he
  have hh : (1 / lam) * lam = 1 := by rw [one_div, inv_mul_cancel₀ h0.ne']
  have hΓ : Real.Gamma 2 = 1 := by simp
  have hμ : -1 < (1 / lam) * lam := by rw [hh]; norm_num
  have hc : (∫ x, |x| ^ (1 / lam) ∂(powExpLaw lam : Measure ℝ)) < 1 + 1 / (2 * lam) := by
    rw [GammaMoments.integral_powExpLaw_rpow hμ, hh, one_add_one_eq_two, hΓ, lt_add_iff_pos_right]
    positivity
  refine not_convInLp_of_liminf_gt _ Ls _ hd
    (GammaMoments.integrable_powExpLaw_rpow hμ) _ hc ?_
  have hlt : 1 + 1 / (2 * lam) < 1 + 1 / lam :=
    add_lt_add_of_le_of_lt le_rfl (one_div_lt_one_div_of_lt h0 (show lam < 2 * lam by linarith))
  exact ((theorem5_i_moment_crit_proof lam h0 h1).eventually (lt_mem_nhds hlt)).mono
    fun N hN => by
      dsimp only [Ls]
      rw [abs_moment_lawOf lam N (one_div_nonneg.mpr h0.le)]
      exact hN.le

/-- Above the subcritical moment threshold the first crossing gives the leading term. -/
theorem theorem5_i_moment_large_proof (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (p : ℝ)
    (hp : 1 / lam < p) :
    (fun N => expect lam N fun x => ((S x : ℝ) / (N : ℝ) ^ (1 - lam)) ^ p) ~[atTop]
      fun N => (N : ℝ) ^ (p * lam - 1) / lam := by
  have hp0 := (one_div_pos.mpr h0).trans hp
  have hq : 0 < p * lam - 1 := sub_pos.mpr ((div_lt_iff₀ h0).mp hp)
  have he : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (p * lam - 1) / lam ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact div_ne_zero (Real.rpow_pos_of_pos (by exact_mod_cast hN) _).ne' h0.ne'
  apply (Asymptotics.isEquivalent_iff_tendsto_one he).2
  have ht := scaled_moment_limit h0 h1 hp0 hq.le
    (q := p * lam - 1) (by rw [sub_self])
  have ht' := ht.const_mul lam
  simp only [sub_self, ite_true, hq.ne', ite_false, add_zero, one_div,
    mul_inv_cancel₀ h0.ne'] at ht'
  refine ht'.congr fun N => ?_
  simp only [Pi.div_apply, Dn.dN, div_div_eq_mul_div]
  ring

end ChaseEscape.Thm
