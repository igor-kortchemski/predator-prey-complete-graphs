module

public import ChaseEscape.Clocks.Race
public import ChaseEscape.Est.DeathMGF

/-! The birth count at the final death epoch, expressed through independent epoch laws. -/

public section

open MeasureTheory ProbabilityTheory Filter Set Real

namespace ChaseEscape.Est

/-- The probability of a measurable relation between independent epochs is the integral
of its section probabilities. -/
theorem YStar.measureReal_relation_eq_integral {X Y : ClockSpace → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y clockMeasure)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    clockMeasure.real {ω | (X ω, Y ω) ∈ A} =
      ∫ ω, clockMeasure.real {v | (X ω, Y v) ∈ A} ∂clockMeasure := by
  have hL : HasLaw (fun ω => (X ω, Y ω))
      ((clockMeasure.map X).prod (clockMeasure.map Y)) clockMeasure :=
    hXY.hasLaw_prod ⟨hX.aemeasurable, rfl⟩ ⟨hY.aemeasurable, rfl⟩
  calc
    _ = ((clockMeasure.map X).prod (clockMeasure.map Y)).real A := hL.measureReal_eq hA
    _ = _ := ?_
  rw [← integral_indicator_one hA]
  change (∫ z, A.indicator (fun _ => (1 : ℝ)) z ∂(clockMeasure.map X).prod
    (clockMeasure.map Y)) = _
  rw [integral_prod _ ((integrable_const 1).indicator hA)]
  rw [integral_map hX.aemeasurable]
  · congr 1
    funext x
    have hx : Measurable (Prod.mk (X x) : ℝ → ℝ × ℝ) := measurable_const.prodMk measurable_id
    change _ = clockMeasure.real (Y ⁻¹' (Prod.mk (X x) ⁻¹' A))
    rw [← map_measureReal_apply hY (hA.preimage hx), ← integral_indicator_one (hA.preimage hx)]
    rfl
  · exact (((integrable_const (1 : ℝ)).indicator hA).integral_prod_left).aestronglyMeasurable

/-- The probability of finishing the deaths before the kth birth is the expected geometric CDF. -/
theorem YStar.measureReal_sigma_lt_rho (lam : ℝ) (hlam : 0 < lam) (N k : ℕ) :
    clockMeasure.real {ω | sigma lam N N ω < rho k ω} =
      ∫ ω, (1 - (1 - exp (-sigma lam N N ω)) ^ k) ∂clockMeasure := by
  change clockMeasure.real {ω | (sigma lam N N ω, rho k ω) ∈ {z : ℝ × ℝ | z.1 < z.2}} = _
  rw [measureReal_relation_eq_integral (K1.measurable_sigma lam N N) (K1.measurable_rho k)
    (A1.indepFun_sigma_rho lam N N k) (measurableSet_lt measurable_fst measurable_snd)]
  change (∫ ω, clockMeasure.real {v | sigma lam N N ω < rho k v} ∂clockMeasure) = _
  apply integral_congr_ae
  filter_upwards [K1.ae_positive] with ω hω
  have hs : 0 ≤ sigma lam N N ω :=
    Finset.sum_nonneg fun i _ => div_nonneg (hω.1 i).le (by positivity)
  have he : {v | sigma lam N N ω < rho k v} = {v | rho k v ≤ sigma lam N N ω}ᶜ := by
    ext v
    change sigma lam N N ω < rho k v ↔ ¬ rho k v ≤ sigma lam N N ω
    exact not_le.symm
  rw [he, measureReal_compl (measurableSet_le (K1.measurable_rho _) measurable_const),
    K3.rho_cdf k hs]
  simp [measureReal_def]

private theorem measureReal_rho_le_sigma (lam : ℝ) (hlam : 0 < lam) (N k : ℕ) :
    clockMeasure.real {ω | rho k ω ≤ sigma lam N N ω} =
      ∫ ω, (1 - exp (-sigma lam N N ω)) ^ k ∂clockMeasure := by
  change clockMeasure.real {ω | (sigma lam N N ω, rho k ω) ∈ {z : ℝ × ℝ | z.2 ≤ z.1}} = _
  rw [YStar.measureReal_relation_eq_integral (K1.measurable_sigma lam N N) (K1.measurable_rho k)
    (A1.indepFun_sigma_rho lam N N k) (measurableSet_le measurable_snd measurable_fst)]
  change (∫ ω, clockMeasure.real {v | rho k v ≤ sigma lam N N ω} ∂clockMeasure) = _
  apply integral_congr_ae
  filter_upwards [K1.ae_positive] with ω hω
  exact K3.rho_cdf k (Finset.sum_nonneg fun i _ =>
    div_nonneg (hω.1 i).le (by positivity))

private theorem birth_count_iff {ω : ClockSpace} (hω : ∀ i, 0 < ω.2 i)
    (hdiv : Tendsto (fun k => rho k ω) atTop atTop) {t : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    k < rProc t ω ↔ rho k ω ≤ t := by
  let B := {i : ℕ | 1 ≤ i ∧ rho i ω ≤ t}
  have hm := K1.rho_strictMono hω
  have hsub {j : ℕ} (hj : t < rho j ω) : B ⊆ (Finset.Ico 1 j : Set ℕ) := by
    intro i hi
    exact Finset.mem_Ico.mpr ⟨hi.1, lt_of_not_ge fun h =>
      (not_lt_of_ge ((hm.monotone h).trans hi.2)) hj⟩
  change k < 1 + B.ncard ↔ _
  constructor
  · intro h
    by_contra! h'
    have hb := ncard_le_ncard (hsub h') (Finset.finite_toSet _)
    rw [ncard_coe_finset, Nat.card_Ico] at hb
    omega
  · intro ht
    obtain ⟨j, hj⟩ := (hdiv.eventually_gt_atTop t).exists
    have hB := (Finset.finite_toSet _).subset (hsub hj)
    have hsub' : (Finset.Ico 1 (k + 1) : Set ℕ) ⊆ B := by
      intro i hi
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
      exact ⟨hi₁, (hm.monotone (by omega : i ≤ k)).trans ht⟩
    have hb := ncard_le_ncard hsub' hB
    rw [ncard_coe_finset, Nat.card_Ico] at hb
    omega

/-- The birth population at the final death epoch has a geometric mixture tail. -/
theorem YStar.measureReal_count_gt (lam : ℝ) (hlam : 0 < lam) (N k : ℕ) :
    clockMeasure.real {ω | k < rProc (sigma lam N N ω) ω} =
      ∫ ω, (1 - exp (-sigma lam N N ω)) ^ k ∂clockMeasure := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have he : {ω | 0 < rProc (sigma lam N N ω) ω} = (univ : Set ClockSpace) := by
      ext ω
      simp [rProc]
    simp [he, measureReal_def]
  · rw [← measureReal_rho_le_sigma lam hlam N k]
    apply measureReal_congr
    filter_upwards [K1.ae_positive, K1.ae_rho_tendsto] with ω hw hd
    exact propext (birth_count_iff hw.2 hd hk)

private theorem measureReal_rho_lt_sigma (lam : ℝ) (hlam : 0 < lam) (N k : ℕ) :
    clockMeasure.real {ω | rho k ω < sigma lam N N ω} =
      ∫ ω, (1 - (1 - exp (-(lam * rho k ω))) ^ N) ∂clockMeasure := by
  change clockMeasure.real {ω | (rho k ω, sigma lam N N ω) ∈ {z : ℝ × ℝ | z.1 < z.2}} = _
  rw [YStar.measureReal_relation_eq_integral (K1.measurable_rho k) (K1.measurable_sigma lam N N)
    (A1.indepFun_sigma_rho lam N N k).symm (measurableSet_lt measurable_fst measurable_snd)]
  change (∫ ω, clockMeasure.real {v | rho k ω < sigma lam N N v} ∂clockMeasure) = _
  apply integral_congr_ae
  filter_upwards [K1.ae_positive] with ω hω
  have hr : 0 ≤ rho k ω := Finset.sum_nonneg fun i _ => div_nonneg (hω.2 i).le (by positivity)
  have he : {v | rho k ω < sigma lam N N v} = {v | sigma lam N N v ≤ rho k ω}ᶜ := by
    ext v
    exact (not_le (α := ℝ)).symm
  rw [he, measureReal_compl (measurableSet_le (K1.measurable_sigma lam N N) measurable_const),
    K3.sigma_full_cdf hlam N hr]
  simp [measureReal_def]

/-- A Gamma moment bounds the tail of the birth count at every positive index. -/
theorem YStar.measureReal_count_gt_le (lam : ℝ) (hlam : 0 < lam) (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    clockMeasure.real {ω | k < rProc (sigma lam N N ω) ω} ≤
      Gamma (1 + lam) * N * (k : ℝ) ^ (-lam) := by
  have he : clockMeasure.real {ω | k < rProc (sigma lam N N ω) ω} =
      clockMeasure.real {ω | rho k ω < sigma lam N N ω} := by
    rw [YStar.measureReal_count_gt lam hlam N k, ← measureReal_rho_le_sigma lam hlam N k]
    apply measureReal_congr
    filter_upwards [K1.ae_sigma_ne_rho lam N N hk] with ω hω
    exact propext (le_iff_lt_or_eq.trans (or_iff_left (Ne.symm hω)))
  rw [he, measureReal_rho_lt_sigma lam hlam N k]
  have hb : ∀ᵐ ω ∂clockMeasure, exp (-(lam * rho k ω)) ≤ 1 := by
    filter_upwards [K1.ae_positive] with ω hω
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam.le
      (Finset.sum_nonneg fun i _ => div_nonneg (hω.2 i).le (by positivity))))
  have hm : Measurable (fun ω => exp (-(lam * rho k ω))) :=
    (measurable_const.mul (K1.measurable_rho k)).neg.exp
  have hi {f : ClockSpace → ℝ} (hf : Measurable f)
      (hf' : ∀ᵐ ω ∂clockMeasure, f ω ∈ Icc (0 : ℝ) 1) : Integrable f clockMeasure :=
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable <| hf'.mono fun ω hω => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hω.1] using hω.2
  have hq := hi hm (hb.mono fun ω h => ⟨(exp_pos _).le, h⟩)
  have hF : Integrable (fun ω => 1 - (1 - exp (-(lam * rho k ω))) ^ N) clockMeasure := by
    apply hi (measurable_const.sub ((measurable_const.sub hm).pow_const N))
    filter_upwards [hb] with ω hω
    change 1 - (1 - exp (-(lam * rho k ω))) ^ N ∈ Icc (0 : ℝ) 1
    have hlo := sub_nonneg.mpr hω
    exact ⟨sub_nonneg.mpr (pow_le_one₀ hlo (by linarith [exp_pos (-(lam * rho k ω))])),
      sub_le_self _ (pow_nonneg hlo _)⟩
  calc
    _ ≤ ∫ ω, (N : ℝ) * exp (-(lam * rho k ω)) ∂clockMeasure := by
      apply integral_mono_ae hF (hq.const_mul _)
      filter_upwards [hb] with ω hω
      have hh := one_add_mul_le_pow (a := -exp (-(lam * rho k ω))) (by linarith) N
      simp only [← sub_eq_add_neg, mul_neg] at hh
      linarith
    _ = (N : ℝ) * mgf (rho k) clockMeasure (-lam) := by
      rw [integral_const_mul]
      simp only [mgf, neg_mul]
    _ ≤ _ := by
      rw [mul_comm (Gamma (1 + lam)) (N : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (E3.mgf_rho_neg_le hlam.le hk) (by positivity)

/-- At the critical rate the final death and birth epochs at equal size are symmetric. -/
theorem YStar.measureReal_race_critical {N : ℕ} (hN : 0 < N) :
    clockMeasure.real {ω | sigma 1 N N ω < rho N ω} = 1 / 2 := by
  have hs : MeasurePreserving (Prod.swap : ClockSpace → ClockSpace) clockMeasure clockMeasure := by
    let _ := isProbabilityMeasure_expMeasure (r := 1) one_pos
    unfold clockMeasure
    exact Measure.measurePreserving_swap
  have he : clockMeasure.real {ω | rho N ω < sigma 1 N N ω} =
      clockMeasure.real {ω | sigma 1 N N ω < rho N ω} := by
    have hset : {ω | rho N ω < sigma 1 N N ω} =
        Prod.swap ⁻¹' {ω | sigma 1 N N ω < rho N ω} := by
      ext ω
      change rho N ω < sigma 1 N N ω ↔ sigma 1 N N ω.swap < rho N ω.swap
      simp [sigma, rho, Nat.Ico_zero_eq_range]
    rw [hset, ← map_measureReal_apply hs.measurable
      (measurableSet_lt (K1.measurable_sigma 1 N N) (K1.measurable_rho N)), hs.map_eq]
  have hc : clockMeasure.real {ω | rho N ω < sigma 1 N N ω} =
      clockMeasure.real {ω | sigma 1 N N ω < rho N ω}ᶜ := by
    apply measureReal_congr
    filter_upwards [K1.ae_sigma_ne_rho 1 N N hN] with ω hω
    change (rho N ω < sigma 1 N N ω) = (¬ sigma 1 N N ω < rho N ω)
    exact propext (lt_iff_le_and_ne.trans (and_iff_left (Ne.symm hω)) |>.trans not_lt.symm)
  rw [measureReal_compl (measurableSet_lt (K1.measurable_sigma 1 N N) (K1.measurable_rho N))] at hc
  have hu : clockMeasure.real univ = 1 := by simp [measureReal_def]
  linarith

end ChaseEscape.Est
