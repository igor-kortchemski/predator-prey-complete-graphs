module

public import ChaseEscape.Est.Lemma45
public import ChaseEscape.Clocks.Prop12
public import ChaseEscape.Clocks.FinalTransfer

/-! The relative error in approximating subcritical extinction by the last-epoch race. -/

public section

open MeasureTheory ProbabilityTheory Filter Set Real Asymptotics
open scoped Topology BigOperators

namespace ChaseEscape.Est

/-- The last death precedes the (N)th birth. -/
@[expose] def RelativeC.race (lam : ℝ) (N : ℕ) : Set ClockSpace :=
  {ω | sigma lam N N ω < rho N ω}

/-- All susceptible vertices have been infected at the terminal state of the merge. -/
@[expose] def RelativeC.extinction (lam : ℝ) (N : ℕ) : Set ClockSpace :=
  mergeFinal lam N ⁻¹' Eext

namespace RelativeC

private def window (lam : ℝ) (N : ℕ) (h : ℝ) : Set ClockSpace :=
  {ω | sigma lam N N ω < rho N ω ∧ rho N ω ≤ sigma lam N N ω + h}

private theorem band_le (lam : ℝ) (h0 : 0 < lam) {N : ℕ} (hN : 1 ≤ N)
    {h : ℝ} (hh : 0 ≤ h) :
    clockMeasure.real (window lam N h) ≤
      (h * Gamma (1 + 1 / lam)) * (N : ℝ) ^ (1 - 1 / lam) := by
  let q := fun ω => exp (-sigma lam N N ω)
  have heq : clockMeasure.real (window lam N h) =
      ∫ ω, clockMeasure.real (rho N ⁻¹' Ioc (sigma lam N N ω) (sigma lam N N ω + h))
        ∂clockMeasure := by
    change clockMeasure.real {ω | (sigma lam N N ω, rho N ω) ∈
      {z : ℝ × ℝ | z.1 < z.2 ∧ z.2 ≤ z.1 + h}} = _
    have hm : MeasurableSet {z : ℝ × ℝ | z.1 < z.2 ∧ z.2 ≤ z.1 + h} :=
      (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add_const h))
    exact YStar.measureReal_relation_eq_integral (K1.measurable_sigma lam N N)
      (K1.measurable_rho N) (A1.indepFun_sigma_rho lam N N N) hm
  have hq : Integrable q clockMeasure := by
    apply (integrable_const (1 : ℝ)).mono' (K1.measurable_sigma lam N N).neg.exp.aestronglyMeasurable
    filter_upwards [K1.ae_positive] with ω hw
    have hs : 0 ≤ sigma lam N N ω :=
      Finset.sum_nonneg fun i _ => div_nonneg (hw.1 i).le (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  rw [heq]
  calc
    _ ≤ ∫ ω, (h * N) * q ω ∂clockMeasure := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
        (hq.const_mul _)
      filter_upwards [K1.ae_positive] with ω hw
      let s := sigma lam N N ω
      have hs : 0 ≤ s :=
        Finset.sum_nonneg fun i _ => div_nonneg (hw.1 i).le (by positivity)
      have hset : Ioc s (s + h) = Iic (s + h) \ Iic s := by
        ext t
        exact and_comm.trans (by simp only [Set.mem_sdiff, mem_Iic, not_le])
      change clockMeasure.real (rho N ⁻¹' Ioc s (s + h)) ≤ (h * N) * exp (-s)
      rw [hset, preimage_sdiff, measureReal_sdiff
        (preimage_mono (Iic_subset_Iic.mpr (le_add_of_nonneg_right hh)))
        (measurableSet_Iic.preimage (K1.measurable_rho N))]
      change clockMeasure.real {v | rho N v ≤ s + h} -
        clockMeasure.real {v | rho N v ≤ s} ≤ _
      rw [K3.rho_cdf N (by linarith : 0 ≤ s + h), K3.rho_cdf N hs]
      let x := 1 - exp (-(s + h))
      let y := 1 - exp (-s)
      have hy : 0 ≤ y := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
      have hxy : y ≤ x := sub_le_sub_left (exp_le_exp.mpr (by linarith)) _
      have hx : x ≤ 1 := sub_le_self _ (exp_pos _).le
      have hpow := abs_pow_sub_pow_le (a := x) (b := y) (n := N)
      rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy _)),
        abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (hy.trans hxy),
        abs_of_nonneg hy, max_eq_left hxy] at hpow
      have hd : x - y ≤ h * exp (-s) := by
        dsimp [x, y]
        rw [neg_add, exp_add]
        nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp (-h)) (exp_pos (-s)).le]
      change x ^ N - y ^ N ≤ _
      calc
        _ ≤ ((x - y) * N) * x ^ (N - 1) := hpow
        _ ≤ (h * exp (-s)) * N :=
          (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (hy.trans hxy) hx)).trans
            (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg N))
        _ = _ := by ring
    _ = (h * N) * mgf (sigma lam N N) clockMeasure (-1) := by
      rw [integral_const_mul]
      simp [q, mgf]
    _ ≤ (h * N) * (Gamma (1 + 1 / lam) * (N : ℝ) ^ (-(1 / lam))) := by
      rw [E3.mgf_sigma_endpoint_neg lam h0 N zero_le_one]
      exact mul_le_mul_of_nonneg_left (E3.mgf_rho_neg_le (by positivity) hN) (by positivity)
    _ = _ := by
      have hn : 0 < (N : ℝ) := by exact_mod_cast hN
      rw [show 1 - 1 / lam = 1 + -(1 / lam) by ring, rpow_add hn, rpow_one]
      ring

/-- On the good set extinction implies that the last death precedes the final birth. -/
theorem ae_extinction_subset_race (lam : ℝ) (h0 : 0 < lam) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ ω ∂clockMeasure, ω ∈ extinction lam N → ω ∈ race lam N := by
  filter_upwards [Clocks.proposition1_2_i_event lam h0 N hN, K1.ae_good lam N] with ω he hw hE
  change S (mergeFinal lam N ω) = 0 at hE
  have hg : ∀ t ∈ Icc 0 (sigma lam N N ω), rProc t ω ≤ sbar lam N t ω + 1 := he ▸ hE
  change sigma lam N N ω < rho N ω
  by_contra! hle
  have ht : 0 ≤ rho N ω := by
    rw [← K1.rho_zero ω]
    exact (K1.rho_strictMono hw.birth_pos).monotone (Nat.zero_le N)
  have hb := (K2.le_birthCount_iff hw ht N).mpr le_rfl
  have hd : N ≤ sbar lam N (rho N ω) ω := by
    have := hg (rho N ω) ⟨ht, hle⟩
    omega
  exact hw.no_ties N N hN (le_antisymm ((K2.le_sbar_iff h0 hw ht le_rfl).mp hd) hle)

private theorem decomposition (lam : ℝ) (h0 : 0 < lam) (N : ℕ) (hN : 1 ≤ N) (δ h : ℝ) :
    clockMeasure.real (race lam N \ extinction lam N) ≤
      clockMeasure.real (race lam N ∩ A2.crossing lam N 1) +
      (∑ k ∈ (Finset.Icc 2 N).filter (fun k : ℕ => (k : ℝ) ≤ δ * N),
        clockMeasure.real (race lam N ∩ A2.crossing lam N k)) +
      (∑ k ∈ (Finset.Icc 2 N).filter (fun k : ℕ => δ * N < (k : ℝ)),
        clockMeasure.real (A2.earlyCrossing lam N k h)) +
      clockMeasure.real (window lam N h) := by
  classical
  let F := race lam N ∩ A2.crossing lam N 1
  let B := ⋃ k ∈ (Finset.Icc 2 N).filter (fun k : ℕ => (k : ℝ) ≤ δ * N),
    race lam N ∩ A2.crossing lam N k
  let C := ⋃ k ∈ (Finset.Icc 2 N).filter (fun k : ℕ => δ * N < (k : ℝ)),
    A2.earlyCrossing lam N k h
  let Q := race lam N \ extinction lam N
  let U := F ∪ B ∪ C ∪ window lam N h
  have hsub : ∀ᵐ ω ∂clockMeasure, ω ∈ Q → ω ∈ U := by
    filter_upwards [Clocks.proposition1_2_i_event lam h0 N hN, K1.ae_good lam N]
      with ω he hw hmem
    obtain ⟨hQ, hE⟩ := hmem
    change sigma lam N N ω < rho N ω at hQ
    change ¬ S (mergeFinal lam N ω) = 0 at hE
    have hv : ¬ ∀ t ∈ Icc 0 (sigma lam N N ω), rProc t ω ≤ sbar lam N t ω + 1 := he ▸ hE
    push Not at hv
    obtain ⟨t, ht, hviol⟩ := hv
    let k := sbar lam N t ω + 1
    have hb := (K2.le_birthCount_iff hw ht.1 k).mp (by dsimp [k]; omega)
    have hkN : k < N := by
      by_contra! hk
      exact (not_le_of_gt (ht.2.trans_lt hQ))
        (((K1.rho_strictMono hw.birth_pos).monotone hk).trans hb)
    have hd : t < sigma lam N k ω := lt_of_not_ge fun hd => by
      have := (K2.le_sbar_iff h0 hw ht.1 hkN.le).mpr hd
      dsimp [k] at this
      omega
    have hc : ω ∈ A2.crossing lam N k := hb.trans_lt hd
    by_cases hfirst : k = 1
    · exact Or.inl (Or.inl (Or.inl ⟨hQ, hfirst ▸ hc⟩))
    have hk : k ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨by dsimp [k] at *; omega, hkN.le⟩
    by_cases hs : (k : ℝ) ≤ δ * N
    · exact Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hs⟩, hQ, hc⟩)))
    by_cases hbnd : rho N ω ≤ sigma lam N N ω + h
    · exact Or.inr ⟨hQ, hbnd⟩
    · have hσ := (K1.sigma_strictMonoOn h0 N hw.death_pos).monotoneOn
        hkN.le (by simp : N ∈ Iic N) hkN.le
      have hc' : rho k ω < sigma lam N k ω := hc
      have hh : h ≤ rho N ω - rho k ω := by linarith
      exact Or.inl (Or.inr (mem_iUnion₂.mpr
        ⟨k, Finset.mem_filter.mpr ⟨hk, lt_of_not_ge hs⟩, hc, hh⟩))
  have heq : Q ∩ U =ᵐ[clockMeasure] Q := by
    filter_upwards [hsub] with ω hw
    exact propext ⟨And.left, fun h => ⟨h, hw h⟩⟩
  calc
    _ = clockMeasure.real (Q ∩ U) := (measureReal_congr heq).symm
    _ ≤ clockMeasure.real U := measureReal_mono inter_subset_right
    _ ≤ clockMeasure.real F + clockMeasure.real B + clockMeasure.real C +
        clockMeasure.real (window lam N h) :=
      (measureReal_union_le _ _).trans (add_le_add_left
        ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)) _)
    _ ≤ _ := by
      exact add_le_add_left (add_le_add
        (add_le_add_right (measureReal_biUnion_finset_le _ _) _)
        (measureReal_biUnion_finset_le _ _)) _

private theorem prefix_sum_le (lam δ : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (hδ : δ ≤ 1 / 2) (hδ' : δ ≤ lam / 16) :
    ∃ C > 0, ∀ N : ℕ, 0 < N →
      (∑ k ∈ (Finset.Icc 2 N).filter (fun k : ℕ => (k : ℝ) ≤ δ * N),
        clockMeasure.real (race lam N ∩ A2.crossing lam N k)) ≤
      (C / (N : ℝ) ^ 2) * (N : ℝ) ^ (1 - 1 / lam) := by
  let a := 1 / lam
  have ha : 1 < a := (lt_div_iff₀ h0).mpr (by simpa using h1)
  let G := Gamma (1 + a)
  have hG : 0 < G := Gamma_pos_of_pos (by linarith)
  obtain ⟨C, hC, hsum⟩ := A2.small_crossing_sum lam δ h0 hδ hδ' 2
  let D := G / (2 : ℝ) ^ (1 - a)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D * C, by positivity, fun N hN => ?_⟩
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  let s := (Finset.Icc 2 N).filter (fun k : ℕ => (k : ℝ) ≤ δ * N)
  calc
    _ ≤ ∑ k ∈ s, clockMeasure.real (A2.crossing lam N k) *
        (D * (N : ℝ) ^ (1 - a)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk₂ : (k : ℝ) ≤ (N : ℝ) / 2 :=
        (Finset.mem_filter.mp hk).2.trans (by linarith [mul_le_mul_of_nonneg_right hδ hn.le])
      have hkN : k < N := by exact_mod_cast (show (k : ℝ) < N by linarith)
      have hm : 0 < (N : ℝ) - k := by linarith
      have hr := PrefixB.measureReal_joint_le_gamma lam h0 hkN
      rw [Nat.cast_sub hkN.le] at hr
      have hp : ((N : ℝ) - k) ^ (1 - a) ≤ ((N : ℝ) / 2) ^ (1 - a) :=
        rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      refine hr.trans (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
      change ((N : ℝ) - k) * G * ((N : ℝ) - k) ^ (-a) ≤ _
      rw [show ((N : ℝ) - k) * G * ((N : ℝ) - k) ^ (-a) =
          G * ((N : ℝ) - k) ^ (1 - a) by
        rw [show 1 - a = 1 + -a by ring, rpow_add hm, rpow_one]; ring]
      refine (mul_le_mul_of_nonneg_left hp hG.le).trans_eq ?_
      rw [div_rpow hn.le (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp [D]
      ring
    _ ≤ (C / (N : ℝ) ^ 2) * (D * (N : ℝ) ^ (1 - a)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hsum N hN) (by positivity)
    _ = _ := by ring

end RelativeC

open RelativeC

/-- Estimate (C). The race event lost to a crossing has negligible relative probability. -/
theorem relativeC (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    (fun N => clockMeasure.real (race lam N \ extinction lam N)) =o[atTop]
      fun N => (N : ℝ) ^ (1 - 1 / lam) := by
  let a := 1 / lam
  have ha : 1 < a := (lt_div_iff₀ h0).mpr (by simpa using h1)
  let G := Gamma (1 + a)
  let δ := min (1 / 2 : ℝ) (lam / 16)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨C, hC, hsmall⟩ := prefix_sum_le lam δ h0 h1 (min_le_left _ _) (min_le_right _ _)
  let scale := fun N : ℕ => (N : ℝ) ^ (1 - a)
  have hfirst : (fun N => clockMeasure.real (race lam N ∩ A2.crossing lam N 1)) =o[atTop] scale :=
    lemma4_5_proof lam h0 h1
  have hlog : Tendsto (fun N : ℕ => 1 / log N) atTop (𝓝 0) := by
    rw [show (fun N : ℕ => 1 / log N) = (fun x : ℝ => x⁻¹) ∘ log ∘ Nat.cast by
      funext N; exact one_div _]
    exact tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hcoef : Tendsto (fun N : ℕ => C / (N : ℝ) ^ 2 + ((N : ℝ)⁻¹) ^ 2 + (1 / log N) * G)
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, ← inv_pow, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, zero_add, zero_mul] using
      (((hinv.pow 2).const_mul C).add (hinv.pow 2)).add (hlog.mul_const G)
  have hu : (fun N => clockMeasure.real (race lam N ∩ A2.crossing lam N 1) +
      (C / (N : ℝ) ^ 2 + ((N : ℝ)⁻¹) ^ 2 + (1 / log N) * G) * scale N) =o[atTop] scale :=
    hfirst.add (by
      simpa only [one_mul] using
        ((isLittleO_one_iff ℝ).mpr hcoef).mul_isBigO (isBigO_refl scale atTop))
  refine IsLittleO.of_bound fun c hc => ?_
  filter_upwards [hu.bound hc, eventually_gt_atTop (1 : ℕ),
    A2.eventually_large_earlyCrossing_sum_le lam δ (a + 1) h0 hδ (by linarith) 2 (by omega)]
    with N hb hN hlarge
  have hn : 1 < (N : ℝ) := by exact_mod_cast hN
  have hh : 0 ≤ 1 / log N := by positivity
  have hpow : (N : ℝ) ^ (-(a + 1)) = ((N : ℝ)⁻¹) ^ 2 * scale N := by
    change (N : ℝ) ^ (-(a + 1)) = ((N : ℝ)⁻¹) ^ 2 * (N : ℝ) ^ (1 - a)
    rw [inv_pow, ← rpow_two, ← rpow_neg (zero_le_one.trans hn.le),
      ← rpow_add (zero_lt_one.trans hn)]
    congr 1
    ring
  rw [norm_of_nonneg measureReal_nonneg]
  refine le_trans ?_ ((le_abs_self _).trans hb)
  calc
    _ ≤ clockMeasure.real (race lam N ∩ A2.crossing lam N 1) +
        (C / (N : ℝ) ^ 2) * scale N + (N : ℝ) ^ (-(a + 1)) +
        ((1 / log N) * G) * scale N :=
      (decomposition lam h0 N (by omega) δ (1 / log N)).trans
        (add_le_add (add_le_add (add_le_add_right (hsmall N (by omega)) _) hlarge)
          (band_le lam h0 (by omega) hh))
    _ = _ := by rw [hpow]; ring

private theorem RelativeC.race_sub_loss (lam : ℝ) (h0 : 0 < lam) {N : ℕ} (hN : 1 ≤ N) :
    clockMeasure.real (race lam N) - clockMeasure.real (race lam N \ extinction lam N) =
      clockMeasure.real (extinction lam N) := by
  have hE : MeasurableSet (extinction lam N) :=
    (MeasurableSet.of_discrete : MeasurableSet Eext).preimage (K1.measurable_mergeFinal lam N)
  have heq : extinction lam N ∩ race lam N =ᵐ[clockMeasure] extinction lam N := by
    filter_upwards [ae_extinction_subset_race lam h0 hN] with ω hw
    exact propext ⟨And.left, fun he => ⟨he, hw he⟩⟩
  rw [← measureReal_congr heq]
  have hs : race lam N \ extinction lam N = race lam N \ (extinction lam N ∩ race lam N) := by
    ext ω
    simp only [Set.mem_sdiff, mem_inter_iff]
    tauto
  have hQm : MeasurableSet (race lam N) :=
    measurableSet_lt (K1.measurable_sigma lam N N) (K1.measurable_rho N)
  rw [hs, measureReal_sdiff inter_subset_right (hE.inter hQm)]
  ring

/-- Estimate (C) expressed as the error in using the clock race for the terminal chain. -/
theorem relativeC_prob (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    (fun N => clockMeasure.real (race lam N) - prob lam N Eext) =o[atTop]
      fun N => (N : ℝ) ^ (1 - 1 / lam) := by
  apply (relativeC lam h0 h1).congr' _ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have he := race_sub_loss lam h0 hN
  rw [K4.prob_eq_clockMeasure lam h0 N hN Eext]
  change _ = clockMeasure.real (race lam N) - clockMeasure.real (extinction lam N)
  linarith

/-- On the clock space, extinction has the same leading term as the final-epoch race. -/
theorem clockMeasure_extinction_asymptotic (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    (fun N => clockMeasure.real (extinction lam N)) ~[atTop]
      fun N => Gamma (1 + 1 / lam) * (N : ℝ) ^ (1 - 1 / lam) := by
  let g := fun N : ℕ => Gamma (1 + 1 / lam) * (N : ℝ) ^ (1 - 1 / lam)
  have hG : 0 < Gamma (1 + 1 / lam) := Gamma_pos_of_pos (by positivity)
  have hQ : (fun N => clockMeasure.real (race lam N)) ~[atTop] g := by
    apply (corollary4_4_proof lam h0 h1).congr_right
    apply Eventually.of_forall
    intro N
    dsimp [g]
    rw [show 1 - 1 / lam = -(1 / lam - 1) by ring, rpow_neg (Nat.cast_nonneg N), div_eq_mul_inv]
  have h := hQ.sub_isLittleO ((relativeC lam h0 h1).const_mul_right hG.ne')
  apply h.congr_left
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact race_sub_loss lam h0 hN

/-- The subcritical extinction asymptotic for the terminal chain law. -/
theorem prob_extinction_asymptotic (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    (fun N => prob lam N Eext) ~[atTop]
      fun N => Gamma (1 + 1 / lam) * (N : ℝ) ^ (1 - 1 / lam) := by
  apply (clockMeasure_extinction_asymptotic lam h0 h1).congr_left
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact (K4.prob_eq_clockMeasure lam h0 N hN Eext).symm

namespace RelativeC

private def raceAt (lam : ℝ) (N k : ℕ) : Set ClockSpace :=
  {ω | sigma lam N N ω < rho k ω}

private theorem measurableSet_raceAt (lam : ℝ) (N k : ℕ) : MeasurableSet (raceAt lam N k) :=
  measurableSet_lt (K1.measurable_sigma lam N N) (K1.measurable_rho k)

private noncomputable def raceSum (lam : ℝ) (N : ℕ) : ℝ :=
  clockMeasure.real (race lam N) +
    ∑ k ∈ Finset.range N, clockMeasure.real (raceAt lam N (k + 1))

private theorem sum_birth_indicators (N r : ℕ) (hr : 1 ≤ r) :
    (∑ k ∈ Finset.range N, if r ≤ k + 1 then (1 : ℝ) else 0) = (↑(N + 1 - r) : ℝ) := by
  induction N with
  | zero => simp [Nat.sub_eq_zero_of_le hr]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    split <;> rename_i h
    · have he : N + 1 + 1 - r = (N + 1 - r) + 1 := by omega
      rw [he, Nat.cast_add, Nat.cast_one]
    · have h₁ : N + 1 - r = 0 := by omega
      have h₂ : N + 1 + 1 - r = 0 := by omega
      simp [h₁, h₂]

private theorem raceSum_error (lam : ℝ) (h0 : 0 < lam) {N : ℕ} (hN : 1 ≤ N) :
    let d := raceSum lam N - expect lam N (fun x => (I x : ℝ))
    0 ≤ d ∧ d ≤ ((N : ℝ) + 1) * clockMeasure.real (race lam N \ extinction lam N) := by
  classical
  dsimp only
  let J := fun ω => (I (mergeFinal lam N ω) : ℝ)
  let H := fun k => (raceAt lam N k).indicator (1 : ClockSpace → ℝ)
  let F := fun ω => H N ω + ∑ k ∈ Finset.range N, H (k + 1) ω
  let D := (race lam N \ extinction lam N).indicator (fun _ => (N : ℝ) + 1)
  have hiH (k : ℕ) : Integrable (H k) clockMeasure :=
    (integrable_const _).indicator (measurableSet_raceAt lam N k)
  have hiF : Integrable F clockMeasure :=
    (hiH N).add (integrable_finsetSum _ fun k _ => hiH (k + 1))
  have hiJ : Integrable J clockMeasure :=
    (K4.hasLaw_mergeFinal lam h0 N hN).integrable_comp
      (Chain.final_integrable (fun x => (I x : ℝ)))
  have hD : MeasurableSet (race lam N \ extinction lam N) :=
    (measurableSet_raceAt lam N N).diff
      ((MeasurableSet.of_discrete : MeasurableSet Eext).preimage (K1.measurable_mergeFinal lam N))
  have hpoint : ∀ᵐ ω ∂clockMeasure, 0 ≤ F ω - J ω ∧ F ω - J ω ≤ D ω := by
    filter_upwards [K1.ae_good lam N, ae_extinction_subset_race lam h0 hN,
      Clocks.proposition1_2_ii_proof lam h0 N hN, Clocks.proposition1_2_iii_proof lam h0 N hN]
      with ω hw hsub hii hiii
    let s := sigma lam N N ω
    let r := rProc s ω
    have hs : 0 ≤ s :=
      Finset.sum_nonneg fun i _ => div_nonneg (hw.death_pos i).le (by positivity)
    have hr : 1 ≤ r := by
      change 1 ≤ 1 + _
      omega
    by_cases hQ : ω ∈ race lam N
    · have hQ' : s < rho N ω := hQ
      have hrN : r ≤ N := by
        by_contra! h
        exact (not_le_of_gt hQ') ((K2.le_birthCount_iff hw hs N).mp (by omega))
      have hH (k : ℕ) : H (k + 1) ω = if r ≤ k + 1 then 1 else 0 := by
        have hiff : ω ∈ raceAt lam N (k + 1) ↔ r ≤ k + 1 := by
          change s < rho (k + 1) ω ↔ _
          rw [← not_le, ← K2.le_birthCount_iff hw hs]
          change (¬ k + 1 ≤ r - 1) ↔ _
          omega
        simp only [H, Set.indicator, hiff, Pi.one_apply]
      have hF : F ω = (↑(N + 2 - r) : ℝ) := by
        have hHN : H N ω = 1 := Set.indicator_of_mem hQ _
        simp only [F, hHN, hH, sum_birth_indicators N r hr]
        have he : N + 2 - r = 1 + (N + 1 - r) := by omega
        rw [he, Nat.cast_add, Nat.cast_one]
      by_cases hE : ω ∈ extinction lam N
      · have hJ : J ω = (↑(N + 2 - r) : ℝ) := by
          exact congrArg (fun n : ℕ => (n : ℝ)) (hii hE).2.1
        rw [hF, hJ, sub_self]
        exact ⟨le_rfl, by simp [D, hE]⟩
      · have hJ : J ω = 0 := by
          change (I (mergeFinal lam N ω) : ℝ) = 0
          rw [(hiii hE).2.2.2.1, Nat.cast_zero]
        have hb : N + 2 - r ≤ N + 1 := by omega
        have hb' : (↑(N + 2 - r) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hb
        rw [hF, hJ, sub_zero, show D ω = (N : ℝ) + 1 from
          Set.indicator_of_mem (show ω ∈ race lam N \ extinction lam N from ⟨hQ, hE⟩) _]
        exact ⟨by positivity, hb'⟩
    · have hnQ : rho N ω ≤ s := le_of_not_gt hQ
      have hF : F ω = 0 := by
        have hHN : H N ω = 0 := Set.indicator_of_notMem hQ _
        dsimp only [F]
        rw [hHN, zero_add]
        apply Finset.sum_eq_zero
        intro k hk
        have hkn := Finset.mem_range.mp hk
        apply Set.indicator_of_notMem
        exact not_lt_of_ge (((K1.rho_strictMono hw.birth_pos).monotone (by omega)).trans hnQ)
      have hJ : J ω = 0 := by
        change (I (mergeFinal lam N ω) : ℝ) = 0
        rw [(hiii (fun he => hQ (hsub he))).2.2.2.1, Nat.cast_zero]
      rw [hF, hJ, sub_self]
      exact ⟨le_rfl, by simp [D, hQ]⟩
  have hFi : (∫ ω, F ω ∂clockMeasure) = raceSum lam N := by
    rw [integral_add (hiH N) (integrable_finsetSum _ fun k _ => hiH (k + 1)),
      integral_finsetSum _ (fun k _ => hiH (k + 1))]
    simp only [H, integral_indicator_one, measurableSet_raceAt]
    rfl
  have hJi : (∫ ω, J ω ∂clockMeasure) = expect lam N (fun x => (I x : ℝ)) :=
    K4.integral_mergeFinal lam h0 N hN (fun x => (I x : ℝ))
  rw [← hFi, ← hJi, ← integral_sub hiF hiJ]
  refine ⟨integral_nonneg_of_ae (hpoint.mono fun _ hw => hw.1), ?_⟩
  have hh := integral_mono_ae (hiF.sub hiJ) ((integrable_const _).indicator hD)
    (hpoint.mono fun _ hw => hw.2)
  change _ ≤ ∫ ω, D ω ∂clockMeasure at hh
  rwa [show (∫ ω, D ω ∂clockMeasure) =
      ((N : ℝ) + 1) * clockMeasure.real (race lam N \ extinction lam N) by
    rw [show D = fun ω => ((N : ℝ) + 1) *
        (race lam N \ extinction lam N).indicator (1 : ClockSpace → ℝ) ω by
      funext ω; simp [D, Set.indicator], integral_const_mul, integral_indicator_one hD]] at hh

private noncomputable def expMoment (lam v : ℝ) (N : ℕ) : ℝ :=
  ∫ ω, exp (-sigma lam N N ω) ^ v ∂clockMeasure

private theorem raceAt_error (lam : ℝ) (h0 : 0 < lam) (N k : ℕ) :
    let d := (k : ℝ) * expMoment lam 1 N - clockMeasure.real (raceAt lam N k)
    0 ≤ d ∧ d ≤ (k : ℝ) ^ 2 * expMoment lam 2 N := by
  dsimp only
  let q := fun ω => exp (-sigma lam N N ω)
  let F := fun ω => 1 - (1 - q ω) ^ k
  have hm : Measurable q := (K1.measurable_sigma lam N N).neg.exp
  have hb : ∀ᵐ ω ∂clockMeasure, q ω ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [K1.ae_positive] with ω hw
    exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr
      (Finset.sum_nonneg fun i _ => div_nonneg (hw.1 i).le (by positivity)))⟩
  have hi {f : ClockSpace → ℝ} (hf : Measurable f)
      (hf' : ∀ᵐ ω ∂clockMeasure, f ω ∈ Icc (0 : ℝ) 1) : Integrable f clockMeasure :=
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable <| hf'.mono fun _ hw => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hw.1] using hw.2
  have hq := hi hm hb
  have hq2 := hi (hm.pow_const 2) (hb.mono fun _ hw =>
    ⟨sq_nonneg _, pow_le_one₀ hw.1 hw.2⟩)
  have hF : Integrable F clockMeasure := by
    apply hi (measurable_const.sub ((measurable_const.sub hm).pow_const k))
    filter_upwards [hb] with ω hw
    change F ω ∈ Icc (0 : ℝ) 1
    exact ⟨sub_nonneg.mpr (pow_le_one₀ (by linarith [hw.2]) (by linarith [hw.1])),
      sub_le_self _ (pow_nonneg (by linarith [hw.2]) _)⟩
  have hscalar {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      0 ≤ (k : ℝ) * x - (1 - (1 - x) ^ k) ∧
        (k : ℝ) * x - (1 - (1 - x) ^ k) ≤ (k : ℝ) ^ 2 * x ^ 2 := by
    have h01 : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [← geom_sum_mul_neg, sub_sub_cancel]
    have he : (k : ℝ) * x - (∑ i ∈ Finset.range k, (1 - x) ^ i) * x =
        ∑ i ∈ Finset.range k, (1 - (1 - x) ^ i) * x := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_const, one_mul, Finset.card_range,
        nsmul_eq_mul, Finset.sum_mul]
    rw [he]
    refine ⟨Finset.sum_nonneg fun _ _ => mul_nonneg
      (sub_nonneg.mpr (pow_le_one₀ h01.1 h01.2)) hx.1, ?_⟩
    calc
      _ ≤ ∑ _i ∈ Finset.range k, (k : ℝ) * x ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hik : (i : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hi).le
        have hb := one_add_mul_sub_le_pow (a := 1 - x) (by linarith [h01.1]) i
        have hle : 1 - (1 - x) ^ i ≤ (k : ℝ) * x := by
          nlinarith only [hb, mul_le_mul_of_nonneg_right hik hx.1]
        simpa only [mul_assoc, pow_two] using mul_le_mul_of_nonneg_right hle hx.1
      _ = _ := by simp [pow_two, mul_assoc]
  have hr : clockMeasure.real (raceAt lam N k) = ∫ ω, F ω ∂clockMeasure :=
    YStar.measureReal_sigma_lt_rho lam h0 N k
  rw [hr]
  change 0 ≤ (k : ℝ) * (∫ ω, q ω ^ (1 : ℝ) ∂clockMeasure) - (∫ ω, F ω ∂clockMeasure) ∧
    (k : ℝ) * (∫ ω, q ω ^ (1 : ℝ) ∂clockMeasure) - (∫ ω, F ω ∂clockMeasure) ≤
      (k : ℝ) ^ 2 * (∫ ω, q ω ^ (2 : ℝ) ∂clockMeasure)
  simp only [rpow_one, rpow_two]
  rw [← integral_const_mul, ← integral_sub (hq.const_mul _) hF, ← integral_const_mul]
  exact ⟨integral_nonneg_of_ae (hb.mono fun _ hx => (hscalar hx).1),
    integral_mono_ae ((hq.const_mul _).sub hF) (hq2.const_mul _)
      (hb.mono fun _ hx => (hscalar hx).2)⟩

private theorem lead_error (lam : ℝ) (h0 : 0 < lam) (N : ℕ) :
    let W := (N : ℝ) * (N + 3) / 2
    let d := W * expMoment lam 1 N - raceSum lam N
    0 ≤ d ∧ d ≤ ((N : ℝ) + 1) * (N : ℝ) ^ 2 * expMoment lam 2 N := by
  dsimp only
  have hsum : (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ)) =
      (N : ℝ) * (N + 1) / 2 := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  let m := expMoment lam 1 N
  let A := fun k : ℕ => (k : ℝ) * m - clockMeasure.real (raceAt lam N k)
  have he : (N : ℝ) * (N + 3) / 2 * m - raceSum lam N =
      A N + ∑ k ∈ Finset.range N, A (k + 1) := by
    simp only [A, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, raceSum]
    change _ = _ - clockMeasure.real (race lam N) + _
    ring
  rw [he]
  refine ⟨add_nonneg (raceAt_error lam h0 N N).1
    (Finset.sum_nonneg fun k _ => (raceAt_error lam h0 N (k + 1)).1), ?_⟩
  have hm : 0 ≤ expMoment lam 2 N := integral_nonneg fun _ => rpow_nonneg (exp_pos _).le _
  calc
    _ ≤ (N : ℝ) ^ 2 * expMoment lam 2 N +
        ∑ _k ∈ Finset.range N, (N : ℝ) ^ 2 * expMoment lam 2 N := by
      refine add_le_add (raceAt_error lam h0 N N).2 (Finset.sum_le_sum fun k hk => ?_)
      have hkn : k + 1 ≤ N := Finset.mem_range.mp hk
      have hc : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hkn
      exact (raceAt_error lam h0 N (k + 1)).2.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc _) hm)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end RelativeC

/-- H7i. The subcritical expected infected count has the Gamma asymptotic for every (0<λ<1). -/
theorem expect_infected_subcritical_asymptotic (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    (fun N => expect lam N fun x => (I x : ℝ)) ~[atTop]
      fun N => Gamma (1 + 1 / lam) / 2 * (N : ℝ) ^ (2 - 1 / lam) := by
  let a := 1 / lam
  have ha : 1 < a := (lt_div_iff₀ h0).mpr (by simpa using h1)
  let G := Gamma (1 + a)
  have hG : 0 < G := Gamma_pos_of_pos (by linarith)
  let W := fun N : ℕ => (N : ℝ) * (N + 3) / 2
  let T := fun N => expect lam N fun x => (I x : ℝ)
  let L := fun N => clockMeasure.real (race lam N \ extinction lam N)
  have hm₁ : Tendsto (fun N : ℕ => (N : ℝ) ^ a * expMoment lam 1 N) atTop (𝓝 G) :=
    E3.tendsto_rpow_mul_integral_endpoint_rpow lam h0 zero_le_one
  have hm₂ : Tendsto (fun N : ℕ => (N : ℝ) ^ (2 * a) * expMoment lam 2 N)
      atTop (𝓝 (Gamma (1 + 2 * a))) := by
    simpa only [a, expMoment, mul_one_div] using
      E3.tendsto_rpow_mul_integral_endpoint_rpow lam h0 (show (0 : ℝ) ≤ 2 by norm_num)
  have hL : Tendsto (fun N : ℕ => L N / (N : ℝ) ^ (1 - a)) atTop (𝓝 0) :=
    (isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN he
      exact ((rpow_pos_of_pos (by exact_mod_cast hN) (1 - a)).ne' he).elim)).mp
      (relativeC lam h0 h1)
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - a)) atTop (𝓝 0) := by
    rw [show 1 - a = -(a - 1) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun N : ℕ => (N : ℝ) ^ (a - 2) * (W N * expMoment lam 1 N - T N))
      atTop (𝓝 0) := by
    have hu := ((hpow.mul hm₂).const_mul 2).add (hL.const_mul 2)
    simp only [zero_mul, mul_zero, add_zero] at hu
    apply squeeze_zero' ?_ ?_ hu
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      exact mul_nonneg (rpow_nonneg (Nat.cast_nonneg N) _)
        (by dsimp [W, T]; linarith [(lead_error lam h0 N).1, (raceSum_error lam h0 hN).1])
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hp : 0 < (N : ℝ) := zero_lt_one.trans_le hn
      have hm : 0 ≤ expMoment lam 2 N := integral_nonneg fun _ => rpow_nonneg (exp_pos _).le _
      have hL₀ : 0 ≤ L N := measureReal_nonneg
      have hlead := (lead_error lam h0 N).2
      have htail := (raceSum_error lam h0 hN).2
      calc
        _ ≤ (N : ℝ) ^ (a - 2) *
            (((N : ℝ) + 1) * (N : ℝ) ^ 2 * expMoment lam 2 N + ((N : ℝ) + 1) * L N) :=
          mul_le_mul_of_nonneg_left (by dsimp [W, T, L]; linarith) (rpow_nonneg hp.le _)
        _ ≤ (N : ℝ) ^ (a - 2) *
            ((2 * (N : ℝ)) * (N : ℝ) ^ 2 * expMoment lam 2 N + (2 * (N : ℝ)) * L N) := by
          gcongr <;> linarith
        _ = _ := by
          have hA : (N : ℝ) ^ (a - 2) * N * (N : ℝ) ^ 2 =
              (N : ℝ) ^ (1 - a) * (N : ℝ) ^ (2 * a) := by
            rw [← rpow_two, ← rpow_add_one hp.ne', ← rpow_add hp, ← rpow_add hp]
            congr 1
            ring
          have hB : (N : ℝ) ^ (a - 2) * N = ((N : ℝ) ^ (1 - a))⁻¹ := by
            rw [← rpow_neg hp.le, ← rpow_add_one hp.ne']
            congr 1
            ring
          change _ = 2 * ((N : ℝ) ^ (1 - a) * ((N : ℝ) ^ (2 * a) * expMoment lam 2 N)) +
            2 * (L N / (N : ℝ) ^ (1 - a))
          rw [div_eq_mul_inv, ← hB, ← mul_assoc ((N : ℝ) ^ (1 - a)), ← hA]
          ring
  have hmain : Tendsto (fun N : ℕ => (N : ℝ) ^ (a - 2) * (W N * expMoment lam 1 N))
      atTop (𝓝 (G / 2)) := by
    have hc := (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul 3)
    rw [mul_zero, add_zero] at hc
    have ht := (hc.div_const 2).mul hm₁
    rw [div_mul_eq_mul_div, one_mul] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    change (1 + 3 * (N : ℝ)⁻¹) / 2 * ((N : ℝ) ^ a * expMoment lam 1 N) = _
    have he : (N : ℝ) ^ a = (N : ℝ) ^ (a - 2) * (N : ℝ) ^ 2 := by
      rw [← rpow_two, ← rpow_add hn]
      congr 1
      ring
    rw [he]
    dsimp [W]
    field_simp
  have hscaled : Tendsto (fun N : ℕ => (N : ℝ) ^ (a - 2) * T N) atTop (𝓝 (G / 2)) := by
    simpa only [sub_zero, mul_sub, sub_sub_cancel] using hmain.sub herr
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact (mul_pos (by positivity : 0 < G / 2)
      (rpow_pos_of_pos (by exact_mod_cast hN) _)).ne'
  · have ht := hscaled.div_const (G / 2)
    rw [div_self (by positivity : G / 2 ≠ 0)] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    change (N : ℝ) ^ (a - 2) * T N / (G / 2) =
      T N / (G / 2 * (N : ℝ) ^ (2 - a))
    rw [show a - 2 = -(2 - a) by ring, rpow_neg hn.le]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

end ChaseEscape.Est
