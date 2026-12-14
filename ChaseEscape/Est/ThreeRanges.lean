module

public import ChaseEscape.Est.DeathMGF
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # The three ranges of crossing indices -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators Topology Asymptotics

namespace ChaseEscape.A2

/-- The crossing at index k. -/
def crossing (lam : ℝ) (N k : ℕ) : Set ClockSpace :=
  {ω | rho k ω < sigma lam N k ω}

/-- A crossing at least h time units before the final birth. -/
def earlyCrossing (lam : ℝ) (N k : ℕ) (h : ℝ) : Set ClockSpace :=
  crossing lam N k ∩ {ω | h ≤ rho N ω - rho k ω}

/-- A crossing at a small index is bounded by the positive death and negative birth moments. -/
theorem small_crossing (lam : ℝ) (hlam : 0 < lam) {N k : ℕ} (hN : 0 < N)
    (hk : (k : ℝ) ≤ (N : ℝ) / 2) :
    clockMeasure.real (crossing lam N k) ≤ (8 * (k : ℝ) / (lam * N)) ^ k := by
  let t : ℝ := lam * N / 4
  have ht : 0 < t := by dsimp [t]; positivity
  have hkN : k ≤ N := by
    exact_mod_cast (show (k : ℝ) ≤ N by linarith)
  have hr (i : ℕ) (hi : i ∈ Finset.Ico (N - k) N) : 2 * t ≤ lam * ((i : ℝ) + 1) := by
    have hi' : (N : ℝ) - k ≤ i := by
      exact_mod_cast (Nat.cast_sub hkN (R := ℝ) ▸
        (show (↑(N - k) : ℝ) ≤ i by exact_mod_cast (Finset.mem_Ico.mp hi).1))
    have h := mul_le_mul_of_nonneg_left (show (N : ℝ) / 2 ≤ i + 1 by linarith) hlam.le
    dsimp [t]
    linarith
  have hmf := A1.mgf_sigma lam N k hlam (fun i hi => (by linarith [hr i hi] :
    t < lam * ((i : ℝ) + 1)))
  have hpos : 0 < mgf (sigma lam N k) clockMeasure t := by
    rw [hmf]
    exact Finset.prod_pos fun i hi => div_pos (by positivity)
      (by linarith [hr i hi])
  have hσ : mgf (sigma lam N k) clockMeasure t ≤ (2 : ℝ) ^ k := by
    rw [hmf]
    calc
      _ ≤ ∏ _i ∈ Finset.Ico (N - k) N, (2 : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro i hi
          exact div_nonneg (by positivity) (by linarith [hr i hi])
        · intro i hi
          rw [div_le_iff₀ (show 0 < lam * ((i : ℝ) + 1) - t by linarith [hr i hi])]
          linarith [hr i hi]
      _ = _ := by simp [Nat.card_Ico, show N - (N - k) = k by omega]
  have hρ : mgf (rho k) clockMeasure (-t) ≤ ((k : ℝ) / t) ^ k := by
    rw [E3.mgf_rho_neg _ ht.le]
    calc
      _ ≤ ∏ _i ∈ Finset.range k, (k : ℝ) / t := by
        apply Finset.prod_le_prod₀
        · intro i _
          positivity
        · intro i hi
          have hi' : (i : ℝ) + 1 ≤ k := by
            exact_mod_cast (show i + 1 ≤ k from Finset.mem_range.mp hi)
          have hd : 0 < (i : ℝ) + 1 + t := by positivity
          exact (div_le_div_of_nonneg_left (by positivity) ht (by linarith)).trans
            (div_le_div_of_nonneg_right hi' ht.le)
      _ = _ := by rw [Finset.prod_const, Finset.card_range]
  have hchernoff := A1.measure_rho_sub_lt_sigma_le lam N k k 0 ht.le hpos
  simp only [sub_zero, mul_zero, exp_zero, one_mul] at hchernoff
  refine hchernoff.trans ?_
  calc
    _ ≤ (2 : ℝ) ^ k * ((k : ℝ) / t) ^ k :=
      mul_le_mul hσ hρ (by rw [E3.mgf_rho_neg _ ht.le]; positivity) (by positivity)
    _ = _ := by
      rw [← mul_pow]
      congr 1
      dsimp [t]
      ring

/-- The sum over small crossing indices starting at d is bounded by a constant times N⁻ᵈ. -/
theorem small_crossing_sum (lam δ : ℝ) (hlam : 0 < lam)
    (hδ₁ : δ ≤ 1 / 2) (hδ₂ : δ ≤ lam / 16) (d : ℕ) :
    ∃ C > 0, ∀ N : ℕ, 0 < N →
      (∑ k ∈ (Finset.Icc d N).filter (fun k : ℕ => (k : ℝ) ≤ δ * N),
        clockMeasure.real (crossing lam N k)) ≤ C / (N : ℝ) ^ d := by
  classical
  let a (k : ℕ) : ℝ := (k : ℝ) ^ d * (1 / 2 : ℝ) ^ k
  have hs : Summable a := summable_pow_mul_geometric_of_norm_lt_one d (by norm_num)
  have ha (k : ℕ) : 0 ≤ a k := by dsimp [a]; positivity
  let C : ℝ := ((8 / lam) ^ d * 2 ^ d) * (1 + ∑' k, a k)
  have hC : 0 < C := by
    have : 0 ≤ ∑' k, a k := tsum_nonneg ha
    dsimp [C]
    positivity
  refine ⟨C, hC, fun N hN => ?_⟩
  let s := (Finset.Icc d N).filter (fun k : ℕ => (k : ℝ) ≤ δ * N)
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hterm (k : ℕ) (hk : k ∈ s) :
      clockMeasure.real (crossing lam N k) ≤
        (((8 / lam) ^ d * 2 ^ d) / (N : ℝ) ^ d) * a k := by
    have hdk := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hx := (Finset.mem_filter.mp hk).2
    have hhalf : (k : ℝ) ≤ (N : ℝ) / 2 := by
      have := mul_le_mul_of_nonneg_right hδ₁ hn.le
      linarith
    have hbase : 8 * (k : ℝ) / (lam * N) ≤ 1 / 2 := by
      rw [div_le_iff₀ (mul_pos hlam hn)]
      have := mul_le_mul_of_nonneg_right hδ₂ hn.le
      linarith
    refine (small_crossing lam hlam hN hhalf).trans ?_
    let x := 8 * (k : ℝ) / (lam * N)
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    calc
      x ^ k = x ^ d * x ^ (k - d) := by rw [← pow_add, Nat.add_sub_of_le hdk]
      _ ≤ x ^ d * (1 / 2 : ℝ) ^ (k - d) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hbase _) (pow_nonneg hx0 _)
      _ = _ := by
        have hx' : x = (8 / lam) * (k : ℝ) / N := by dsimp [x]; ring
        have hp : (1 / 2 : ℝ) ^ (k - d) = 2 ^ d * (1 / 2 : ℝ) ^ k := by
          rw [pow_sub₀ _ (by norm_num : (1 / 2 : ℝ) ≠ 0) hdk, ← inv_pow]
          norm_num
          ring
        rw [hx', hp, div_pow, mul_pow]
        dsimp [a]
        ring
  calc
    _ ≤ ∑ k ∈ s, (((8 / lam) ^ d * 2 ^ d) / (N : ℝ) ^ d) * a k :=
      Finset.sum_le_sum hterm
    _ = (((8 / lam) ^ d * 2 ^ d) / (N : ℝ) ^ d) * ∑ k ∈ s, a k :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (((8 / lam) ^ d * 2 ^ d) / (N : ℝ) ^ d) * (1 + ∑' k, a k) :=
      mul_le_mul_of_nonneg_left ((hs.sum_le_tsum _ (fun k _ => ha k)).trans (by linarith))
        (by positivity)
    _ = _ := by dsimp [C]; ring

/-- The term bound in the middle range. -/
theorem middle_crossing (lam δ : ℝ) (hlam : 0 < lam) (hδ : 0 < δ)
    {N k m : ℕ} (hN : 1 < N) (hk : 1 ≤ k) (hkN : k ≤ N)
    (hm : 1 ≤ m) (hmj : 2 * m ≤ N - k + 1)
    (hlo : δ * (N : ℝ) ≤ k) (hhi : (N : ℝ) / (8 * log N) ≤ (N : ℝ) - k) :
    clockMeasure.real (crossing lam N k) ≤
      (Gamma (1 + (m : ℝ) * lam) * δ ^ (-((m : ℝ) * lam)) * 16 ^ m) *
        (log N) ^ m * (N : ℝ) ^ (-((m : ℝ) * lam)) := by
  let j := N - k + 1
  let t : ℝ := (m : ℝ) * lam
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hj : j ≤ N := by dsimp [j]; omega
  have he : N - j + 1 = k := by dsimp [j]; omega
  have hn : 1 < (N : ℝ) := by exact_mod_cast hN
  have hlog := log_pos hn
  have hjr : (N : ℝ) - k + 1 = j := by simp [j, Nat.cast_sub hkN]
  have hjpos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by dsimp [j]; omega)
  have hratio : 2 * (N : ℝ) / j ≤ 16 * log N := by
    rw [div_le_iff₀ hjpos]
    have h := (div_le_iff₀ (by positivity : 0 < 8 * log N)).mp hhi
    rw [← hjr]
    nlinarith
  have hpow : (k : ℝ) ^ (-t) ≤ δ ^ (-t) * (N : ℝ) ^ (-t) := by
    rw [← mul_rpow hδ.le (by positivity : 0 ≤ (N : ℝ))]
    exact rpow_le_rpow_of_nonpos (by positivity) hlo (neg_nonpos.mpr ht)
  have hA := A1.measure_death_block_gt lam hlam hm hmj hj hk 0 le_rfl
  change _ ≤ exp (t * 0) * Gamma (1 + t) * (k : ℝ) ^ (-t) *
    (2 * (N : ℝ) / j) ^ m at hA
  rw [he] at hA
  simp only [sub_zero, mul_zero, exp_zero, one_mul] at hA
  refine hA.trans ?_
  calc
    _ ≤ Gamma (1 + t) * (δ ^ (-t) * (N : ℝ) ^ (-t)) * (16 * log N) ^ m :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow (Gamma_pos_of_pos (by positivity)).le)
        (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)
        (by positivity)
    _ = _ := by rw [mul_pow]; dsimp [t]; ring

private theorem mgf_rho_diff {N k : ℕ} (hkN : k ≤ N) {t : ℝ}
    (ht : ∀ i ∈ Finset.Ico k N, t < (i : ℝ) + 1) :
    mgf (fun ω => rho N ω - rho k ω) clockMeasure t =
      ∏ i ∈ Finset.Ico k N, ((i : ℝ) + 1) / ((i : ℝ) + 1 - t) := by
  have he : (fun ω => rho N ω - rho k ω) = fun ω =>
      ∑ i ∈ Finset.Ico k N, (1 / ((i : ℝ) + 1)) * K1.coordinate (1, i) ω := by
    funext ω
    rw [rho, rho, ← Finset.sum_range_add_sum_Ico _ hkN, add_sub_cancel_left]
    simp [K1.coordinate, div_eq_mul_inv, mul_comm]
  rw [he, E3.mgf_clock_sum]
  · apply Finset.prod_congr rfl
    intro i hi
    have hp : 0 < (i : ℝ) + 1 := by positivity
    have hd := sub_pos.mpr (ht i hi)
    have hd' : 0 < 1 - t * (1 / ((i : ℝ) + 1)) := by
      rw [mul_one_div, sub_pos, div_lt_iff₀ hp, one_mul]
      exact ht i hi
    field_simp [hp.ne', hd.ne', hd'.ne']
  · intro i hi
    rw [mul_one_div, div_lt_iff₀ (by positivity : 0 < (i : ℝ) + 1), one_mul]
    exact ht i hi

/-- An early crossing at a late index requires an unusually long remaining birth interval. -/
theorem last_crossing (lam : ℝ) {N k : ℕ} (hkN : k ≤ N)
    (hlog : 1 / 4 ≤ log N) (hhi : (N : ℝ) - k ≤ (N : ℝ) / (8 * log N)) :
    clockMeasure.real (earlyCrossing lam N k (1 / log N)) ≤
      exp (-(N : ℝ) / (8 * log N)) := by
  let t : ℝ := (N : ℝ) / 4
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hlogpos : 0 < log N := by linarith
  have hn : 0 < (N : ℝ) := by
    by_contra! h
    have hz : (N : ℝ) = 0 := le_antisymm h (by positivity)
    simp [hz] at hlogpos
  have hk : (N : ℝ) / 2 ≤ k := by
    have hd : (N : ℝ) / (8 * log N) ≤ (N : ℝ) / 2 :=
      div_le_div_of_nonneg_left hn.le (by norm_num) (by linarith)
    linarith
  have hr (i : ℕ) (hi : i ∈ Finset.Ico k N) : 2 * t ≤ (i : ℝ) := by
    have hi' : (k : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
    dsimp [t]
    linarith
  have hmf := mgf_rho_diff hkN (fun i hi => (by linarith [hr i hi] : t < (i : ℝ) + 1))
  have hpos : 0 < mgf (fun ω => rho N ω - rho k ω) clockMeasure t := by
    rw [hmf]
    exact Finset.prod_pos fun i hi => div_pos (by positivity) (by linarith [hr i hi])
  have hmgf : mgf (fun ω => rho N ω - rho k ω) clockMeasure t ≤ (2 : ℝ) ^ (N - k) := by
    rw [hmf]
    calc
      _ ≤ ∏ _i ∈ Finset.Ico k N, (2 : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro i hi
          exact div_nonneg (by positivity) (by linarith [hr i hi])
        · intro i hi
          rw [div_le_iff₀ (show 0 < (i : ℝ) + 1 - t by linarith [hr i hi])]
          linarith [hr i hi]
      _ = _ := by simp [Nat.card_Ico]
  have hsub : earlyCrossing lam N k (1 / log N) ⊆ {ω | 1 / log N ≤ rho N ω - rho k ω} :=
    Set.inter_subset_right
  calc
    _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ exp (-t * (1 / log N)) * mgf (fun ω => rho N ω - rho k ω) clockMeasure t :=
      measure_ge_le_exp_mul_mgf _ ht (mgf_pos_iff.mp hpos)
    _ ≤ exp (-t * (1 / log N)) * exp ((N : ℝ) / (8 * log N)) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      refine hmgf.trans ?_
      calc
        _ ≤ exp 1 ^ (N - k) := pow_le_pow_left₀ (by norm_num) (by
          rw [show (2 : ℝ) = 1 + 1 by norm_num]
          exact add_one_le_exp 1) _
        _ ≤ _ := by
          rw [← exp_nat_mul, mul_one, exp_le_exp, Nat.cast_sub hkN]
          exact hhi
    _ = _ := by rw [← exp_add]; congr 1; dsimp [t]; ring

private theorem eventually_log_pow_le (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (log N) ^ m ≤ c * (N : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) zero_lt_one).bound hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hN
  change ‖log N ^ (m : ℝ)‖ ≤ c * ‖(N : ℝ) ^ (1 : ℝ)‖ at hN
  rw [rpow_natCast, rpow_one, norm_of_nonneg (Nat.cast_nonneg N)] at hN
  exact (le_abs_self _).trans hN

/-- Beyond any positive linear cutoff, early crossing probabilities decay faster than
every inverse power, uniformly over the middle and last ranges. -/
theorem eventually_large_earlyCrossing_le (lam δ b : ℝ) (hlam : 0 < lam)
    (hδ : 0 < δ) (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ N → δ * N ≤ k →
      clockMeasure.real (earlyCrossing lam N k (1 / log N)) ≤ (N : ℝ) ^ (-b) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((b + 2) / lam)
  have hmt := (div_lt_iff₀ hlam).mp hm
  have hm₀ : 0 < (m : ℝ) := by
    exact (div_pos (by linarith) hlam).trans hm
  have hm₁ : 1 ≤ m := by exact_mod_cast hm₀
  let C := Gamma (1 + (m : ℝ) * lam) * δ ^ (-((m : ℝ) * lam)) * 16 ^ m
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlog : ∀ᶠ N : ℕ in atTop, 1 / 4 ≤ log N :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hCN : ∀ᶠ N : ℕ in atTop, C ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (1 : ℕ), hlog, hCN,
    eventually_log_pow_le m zero_lt_one,
    eventually_log_pow_le 1 (by positivity : 0 < (1 / (16 * m) : ℝ)),
    eventually_log_pow_le 2 (by positivity : 0 < (1 / (8 * b) : ℝ))]
    with N hN hlog hCN hlogm hlogone hlogtwo k hk hkN hkl
  have hn : 1 < (N : ℝ) := by exact_mod_cast hN
  have hlogpos : 0 < log N := by linarith
  by_cases hhi : (N : ℝ) / (8 * log N) ≤ (N : ℝ) - k
  · have hmj : 2 * m ≤ N - k + 1 := by
      have hh : log N ≤ (N : ℝ) / (16 * m) := by
        simpa [div_eq_mul_inv, mul_comm] using hlogone
      have hh' : 16 * (m : ℝ) * log N ≤ N := by
        have := (le_div_iff₀ (by positivity : 0 < (16 * m : ℝ))).mp hh
        linarith
      have hf : 2 * (m : ℝ) ≤ (N : ℝ) / (8 * log N) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have : (2 : ℝ) * (m : ℝ) ≤ (↑(N - k + 1) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hkN, Nat.cast_one]
        linarith [hf.trans hhi]
      exact_mod_cast this
    refine (measureReal_mono Set.inter_subset_left (measure_ne_top _ _)).trans
      ((middle_crossing lam δ hlam hδ hN hk hkN hm₁ hmj hkl hhi).trans ?_)
    change C * log N ^ m * (N : ℝ) ^ (-((m : ℝ) * lam)) ≤ _
    have hlogm' : log N ^ m ≤ (N : ℝ) := by simpa only [one_mul] using hlogm
    calc
      _ ≤ (N : ℝ) * N * (N : ℝ) ^ (-((m : ℝ) * lam)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hCN hlogm' (by positivity) (by positivity)) (by positivity)
      _ = (N : ℝ) ^ (2 - (m : ℝ) * lam) := by
        rw [sub_eq_add_neg, rpow_add (by positivity), rpow_two, pow_two]
      _ ≤ _ := rpow_le_rpow_of_exponent_le hn.le (by linarith)
  · refine (last_crossing lam hkN hlog (le_of_lt (lt_of_not_ge hhi))).trans ?_
    have hsq : (log N) ^ 2 * (8 * b) ≤ N := by
      apply (le_div_iff₀ (by positivity : 0 < 8 * b)).mp
      simpa [div_eq_mul_inv, mul_comm] using hlogtwo
    have hh : b * log N ≤ (N : ℝ) / (8 * log N) :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    rw [rpow_def_of_pos (by positivity : 0 < (N : ℝ)), exp_le_exp]
    simpa only [neg_div, neg_mul, mul_neg, mul_comm b] using neg_le_neg hh

/-- The sum outside the small range is eventually bounded by every inverse power. -/
theorem eventually_large_earlyCrossing_sum_le (lam δ b : ℝ) (hlam : 0 < lam)
    (hδ : 0 < δ) (hb : 0 < b) (d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ N : ℕ in atTop,
      (∑ k ∈ (Finset.Icc d N).filter (fun k : ℕ => δ * N < (k : ℝ)),
        clockMeasure.real (earlyCrossing lam N k (1 / log N))) ≤ (N : ℝ) ^ (-b) := by
  classical
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    eventually_large_earlyCrossing_le lam δ (b + 1) hlam hδ (by positivity)]
    with N hN hlarge
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  let s := Finset.Icc d N
  calc
    _ ≤ ∑ _k ∈ s.filter (fun k : ℕ => δ * N < (k : ℝ)), (N : ℝ) ^ (-(b + 1)) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hks, hkp⟩ := Finset.mem_filter.mp hk
      obtain ⟨hd', hkN⟩ := Finset.mem_Icc.mp hks
      exact hlarge k (hd.trans hd') hkN (le_of_lt hkp)
    _ ≤ (N : ℝ) * (N : ℝ) ^ (-(b + 1)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Finset.card_filter_le _ _).trans
        (show s.card ≤ N by dsimp [s]; rw [Nat.card_Icc]; omega)
    _ = _ := by
      rw [show -(b + 1) = -b + -1 by ring, rpow_add hn, rpow_neg_one]
      field_simp [hn.ne']

/-- The combined middle and last sums are little-o of any inverse power. -/
theorem isLittleO_large_earlyCrossing_sum (lam δ b : ℝ) (hlam : 0 < lam)
    (hδ : 0 < δ) (hb : 0 < b) (d : ℕ) (hd : 1 ≤ d) :
    (fun N : ℕ => ∑ k ∈ (Finset.Icc d N).filter (fun k : ℕ => δ * N < (k : ℝ)),
      clockMeasure.real (earlyCrossing lam N k (1 / log N))) =o[atTop]
      (fun N : ℕ => (N : ℝ) ^ (-b)) := by
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  have hdiv : ∀ᶠ N : ℕ in atTop, 1 / c ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (0 : ℕ), hdiv,
    eventually_large_earlyCrossing_sum_le lam δ (b + 1) hlam hδ (by positivity) d hd]
    with N hN hdiv hsum
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [norm_of_nonneg (Finset.sum_nonneg fun _ _ => measureReal_nonneg),
    norm_of_nonneg (rpow_nonneg hn.le _)]
  refine hsum.trans ?_
  rw [show -(b + 1) = -1 + -b by ring, rpow_add hn, rpow_neg_one]
  exact mul_le_mul_of_nonneg_right
    ((inv_le_comm₀ hn hc).mpr (by simpa only [one_div] using hdiv))
    (rpow_nonneg hn.le _)

/-- Summing the three bounds for early crossings from a fixed positive index onward. -/
theorem earlyCrossing_sum_le (lam : ℝ) (hlam : 0 < lam) (d : ℕ) (hd : 1 ≤ d) :
    ∃ C > 0, ∀ᶠ N : ℕ in atTop,
      (∑ k ∈ Finset.Icc d N, clockMeasure.real (earlyCrossing lam N k (1 / log N))) ≤
        C / (N : ℝ) ^ d := by
  classical
  let δ := min (1 / 2 : ℝ) (lam / 16)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨C, hC, hsmall⟩ := small_crossing_sum lam δ hlam (min_le_left _ _)
    (min_le_right _ _) d
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    eventually_large_earlyCrossing_sum_le lam δ d hlam hδ (by positivity) d hd]
    with N hN hlarge
  let s := Finset.Icc d N
  let p (k : ℕ) := (k : ℝ) ≤ δ * N
  let f (k : ℕ) := clockMeasure.real (earlyCrossing lam N k (1 / log N))
  change (∑ k ∈ s, f k) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not s p f]
  have hs : (∑ k ∈ s.filter p, f k) ≤ C / (N : ℝ) ^ d :=
    (Finset.sum_le_sum fun _ _ => measureReal_mono Set.inter_subset_left
      (measure_ne_top _ _)).trans (hsmall N hN)
  have hl : (∑ k ∈ s.filter (fun k => ¬ p k), f k) ≤ 1 / (N : ℝ) ^ d := by
    simpa only [s, p, f, not_le, rpow_neg (Nat.cast_nonneg N), rpow_natCast, one_div] using hlarge
  exact (add_le_add hs hl).trans_eq (add_div _ _ _).symm

end ChaseEscape.A2
