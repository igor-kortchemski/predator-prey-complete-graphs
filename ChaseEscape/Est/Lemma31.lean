module

public import ChaseEscape.Est.ThreeRanges
public import ChaseEscape.Clocks.Merge

/-! # The early crossing event in Lemma 3.1 -/

@[expose] public section

open MeasureTheory Filter Real
open scoped Topology BigOperators

namespace ChaseEscape.Est

/-- The finite union of early crossings, starting at index d. -/
def earlyCrossingsFrom (lam : ℝ) (N d : ℕ) : Set ClockSpace :=
  ⋃ k ∈ Finset.Icc d N, A2.earlyCrossing lam N k (1 / log N)

private theorem rho_nonneg_of_good {lam : ℝ} {N : ℕ} {ω : ClockSpace}
    (hω : K1.Good lam N ω) (k : ℕ) : 0 ≤ rho k ω := by
  rw [← K1.rho_zero ω]
  exact (K1.rho_strictMono hω.birth_pos).monotone (Nat.zero_le k)

/-- On regular clock paths the real interval event is exactly the finite crossing union. -/
theorem earlyCrossingsFrom_two_ae (lam : ℝ) (h0 : 0 < lam) (N : ℕ) :
    {ω | ∃ t ∈ Set.Icc (rho 2 ω)
          (min (rho N ω - 1 / log N) (sigma lam N N ω)),
        sbar lam N t ω + 1 < rProc t ω} =ᵐ[clockMeasure] earlyCrossingsFrom lam N 2 := by
  filter_upwards [K1.ae_good lam N] with ω hω
  simp only [Set.mem_ofPred_eq, earlyCrossingsFrom, Set.mem_iUnion, Finset.mem_Icc,
    A2.earlyCrossing, A2.crossing, Set.mem_inter_iff]
  have hlog : 0 ≤ 1 / log N := one_div_nonneg.mpr (log_natCast_nonneg N)
  have hB := K1.rho_strictMono hω.birth_pos
  apply propext
  constructor
  · rintro ⟨t, ⟨htlo, hthi⟩, hcross⟩
    have ht := (rho_nonneg_of_good hω 2).trans htlo
    let k := rProc t ω - 1
    have hklo : 2 ≤ k := (K2.le_birthCount_iff hω ht 2).mpr htlo
    have hkt : rho k ω ≤ t := (K2.le_birthCount_iff hω ht k).mp le_rfl
    have htN : t ≤ rho N ω := (le_min_iff.mp hthi).1.trans (by linarith)
    have hkN : k ≤ N := hB.le_iff_le.mp (hkt.trans htN)
    have hs : t < sigma lam N k ω := by
      by_contra! h
      have := (K2.le_sbar_iff h0 hω ht hkN).mpr h
      dsimp [k] at this
      omega
    exact ⟨k, ⟨hklo, hkN⟩, hkt.trans_lt hs, by
      have h := (le_min_iff.mp hthi).1
      linarith⟩
  · rintro ⟨k, ⟨hklo, hkN⟩, hcross, hgap⟩
    have ht := rho_nonneg_of_good hω k
    have hb := (K2.le_birthCount_iff hω ht k).mpr le_rfl
    have hd : sbar lam N (rho k ω) ω < k := by
      by_contra! h
      exact hcross.not_ge ((K2.le_sbar_iff h0 hω ht hkN).mp h)
    have hσ := (K1.sigma_strictMonoOn h0 N hω.death_pos).monotoneOn
      (Set.mem_Iic.mpr hkN) (Set.mem_Iic.mpr (le_refl N)) hkN
    exact ⟨rho k ω, ⟨hB.monotone hklo, le_min (by linarith) (hcross.le.trans hσ)⟩,
      by omega⟩

private theorem earlyCrossingsFrom_le (lam : ℝ) (h0 : 0 < lam) (d : ℕ) (hd : 1 ≤ d) :
    ∃ C > 0, ∀ᶠ N : ℕ in atTop,
      clockMeasure.real (earlyCrossingsFrom lam N d) ≤ C / (N : ℝ) ^ d := by
  obtain ⟨C, hC, hs⟩ := A2.earlyCrossing_sum_le lam h0 d hd
  refine ⟨C, hC, hs.mono fun N h => ?_⟩
  exact (measureReal_biUnion_finset_le (Finset.Icc d N)
    (fun k => A2.earlyCrossing lam N k (1 / log N))).trans h

/-- Lemma 3.1b with an index cutoff. For any b, a fixed cutoff d > b gives o(N⁻ᵇ). -/
theorem lemma3_1b (lam : ℝ) (h0 : 0 < lam) (b : ℝ) (d : ℕ)
    (hd : 1 ≤ d) (hb : b < d) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ b * clockMeasure.real (earlyCrossingsFrom lam N d))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := earlyCrossingsFrom_le lam h0 d hd
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (b - d)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_sub, mul_zero] using tendsto_const_nhds.mul ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => mul_nonneg (by positivity) measureReal_nonneg) ?_
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with N hN hn
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_left hN (rpow_nonneg hn'.le _)).trans_eq ?_
  rw [sub_eq_add_neg, rpow_add hn', rpow_neg hn'.le, rpow_natCast]
  ring

/-- The early crossing estimate of Lemma 3.1, in the real interval formulation of its statement. -/
theorem lemma3_1_proof (lam : ℝ) (h0 : 0 < lam) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      clockMeasure.real {ω | ∃ t ∈ Set.Icc (rho 2 ω)
          (min (rho N ω - 1 / Real.log N) (sigma lam N N ω)),
        sbar lam N t ω + 1 < rProc t ω} ≤ C / (N : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := earlyCrossingsFrom_le lam h0 2 (by decide)
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  refine ⟨C + (M : ℝ) ^ 2, by positivity, fun N hN => ?_⟩
  rw [measureReal_congr (earlyCrossingsFrom_two_ae lam h0 N)]
  by_cases hn : M ≤ N
  · exact (hM N hn).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))
  · calc
      _ ≤ 1 := measureReal_le_one
      _ ≤ _ := by
        rw [le_div_iff₀ (by positivity), one_mul]
        have hMN : (N : ℝ) ≤ M := by exact_mod_cast (le_of_lt (lt_of_not_ge hn))
        have hpow := pow_le_pow_left₀ (Nat.cast_nonneg N) hMN 2
        linarith

end ChaseEscape.Est
