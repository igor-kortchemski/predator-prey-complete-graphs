module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Nat

/-!
# Inversion of deterministic counting functions

A strictly increasing sequence diverging like its index is inverted by its first crossing index.
That index is also the cardinality of the corresponding sub-threshold set.  This gives both the
linear asymptotic inversion and stability of finite counts under nearby thresholds.
-/

public section

open Filter Topology Set

namespace ChaseEscape.Inversion

private lemma tendsto_atTop_of_ratio_one {z : ℕ → ℝ}
    (hz : Tendsto (fun j => z j / (j : ℝ)) atTop (𝓝 1)) : Tendsto z atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (Tendsto.atTop_div_const zero_lt_two tendsto_natCast_atTop_atTop)
  filter_upwards [hz.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    eventually_ge_atTop 1] with j hj hj1
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : j ≠ 0))
  rw [lt_div_iff₀ hj0] at hj
  linarith

private lemma exists_ge {z : ℕ → ℝ} (hz : Tendsto z atTop atTop) (y : ℝ) : ∃ j, y ≤ z j :=
  (hz.eventually (eventually_ge_atTop y)).exists

private lemma exists_gt {z : ℕ → ℝ} (hz : Tendsto z atTop atTop) (y : ℝ) : ∃ j, y < z j :=
  (hz.eventually (eventually_gt_atTop y)).exists

private noncomputable def firstGe (z : ℕ → ℝ) (hz : Tendsto z atTop atTop) (y : ℝ) : ℕ :=
  Nat.find (exists_ge hz y)

private noncomputable def firstGt (z : ℕ → ℝ) (hz : Tendsto z atTop atTop) (y : ℝ) : ℕ :=
  Nat.find (exists_gt hz y)

private lemma firstGe_spec {z : ℕ → ℝ} (hz : Tendsto z atTop atTop) (y : ℝ) :
    y ≤ z (firstGe z hz y) := by
  exact Nat.find_spec (exists_ge hz y)

private lemma firstGt_spec {z : ℕ → ℝ} (hz : Tendsto z atTop atTop) (y : ℝ) :
    y < z (firstGt z hz y) := by
  exact Nat.find_spec (exists_gt hz y)

private lemma firstGe_pred {z : ℕ → ℝ} (hz : Tendsto z atTop atTop) (y : ℝ)
    (hk : 0 < firstGe z hz y) : z (firstGe z hz y - 1) < y := by
  exact lt_of_not_ge (Nat.find_min (exists_ge hz y) (Nat.sub_lt hk zero_lt_one))

private lemma firstGt_pred {z : ℕ → ℝ} (hz : Tendsto z atTop atTop) (y : ℝ)
    (hk : 0 < firstGt z hz y) : z (firstGt z hz y - 1) ≤ y := by
  exact le_of_not_gt (Nat.find_min (exists_gt hz y) (Nat.sub_lt hk zero_lt_one))

private lemma lt_set_eq_Iio {z : ℕ → ℝ} (hmono : StrictMono z) (hz : Tendsto z atTop atTop)
    (y : ℝ) : {j | z j < y} = Set.Iio (firstGe z hz y) := by
  ext j
  constructor
  · intro hj
    by_contra hjk
    have hkj : firstGe z hz y ≤ j := Nat.le_of_not_gt hjk
    exact (not_le_of_gt hj) ((firstGe_spec hz y).trans (hmono.monotone hkj))
  · intro hj
    exact lt_of_not_ge (Nat.find_min (exists_ge hz y) hj)

private lemma le_set_eq_Iio {z : ℕ → ℝ} (hmono : StrictMono z) (hz : Tendsto z atTop atTop)
    (y : ℝ) : {j | z j ≤ y} = Set.Iio (firstGt z hz y) := by
  ext j
  constructor
  · intro hj
    by_contra hjk
    have hkj : firstGt z hz y ≤ j := Nat.le_of_not_gt hjk
    exact (not_le_of_gt ((firstGt_spec hz y).trans_le (hmono.monotone hkj))) hj
  · intro hj
    exact le_of_not_gt (Nat.find_min (exists_gt hz y) hj)

private lemma firstGe_tendsto_atTop {ι : Type*} {l : Filter ι} [NeBot l]
    {z : ℕ → ℝ} (hmono : StrictMono z) (hz : Tendsto z atTop atTop) {y : ι → ℝ}
    (hy : Tendsto y l atTop) : Tendsto (fun N => firstGe z hz (y N)) l atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [hy.eventually (eventually_gt_atTop (z M))] with N hN
  by_contra hNM
  have hk : firstGe z hz (y N) < M := Nat.lt_of_not_ge hNM
  have hle : z (firstGe z hz (y N)) ≤ z M := hmono.monotone (Nat.le_of_lt hk)
  exact (not_le_of_gt hN) ((firstGe_spec hz (y N)).trans hle)

private lemma firstGt_tendsto_atTop {ι : Type*} {l : Filter ι} [NeBot l]
    {z : ℕ → ℝ} (hmono : StrictMono z) (hz : Tendsto z atTop atTop) {y : ι → ℝ}
    (hy : Tendsto y l atTop) : Tendsto (fun N => firstGt z hz (y N)) l atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [hy.eventually (eventually_ge_atTop (z M))] with N hN
  by_contra hNM
  have hk : firstGt z hz (y N) < M := Nat.lt_of_not_ge hNM
  have hle : z (firstGt z hz (y N)) ≤ z M := hmono.monotone (Nat.le_of_lt hk)
  exact (not_le_of_gt ((firstGt_spec hz (y N)).trans_le hle)) hN

private lemma tendsto_ratio_of_bracket {ι : Type*} {l : Filter ι} [NeBot l]
    {z : ℕ → ℝ} (hzratio : Tendsto (fun j => z j / (j : ℝ)) atTop (𝓝 1))
    {y : ι → ℝ} {k : ι → ℕ} (hk : Tendsto k l atTop)
    (hupper : ∀ N, y N ≤ z (k N))
    (hlower : ∀ᶠ N in l, z (k N - 1) ≤ y N) :
    Tendsto (fun N => (k N : ℝ) / y N) l (𝓝 1) := by
  have hkpos : ∀ᶠ N in l, 0 < k N := hk.eventually (eventually_gt_atTop 0)
  have hkm : Tendsto (fun N => k N - 1) l atTop := (tendsto_sub_atTop_nat 1).comp hk
  have hkR : Tendsto (fun N => (k N : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hk
  have hmquot : Tendsto (fun N => ((k N - 1 : ℕ) : ℝ) / (k N : ℝ)) l (𝓝 1) := by
    have h : Tendsto (fun N => (1 : ℝ) - (k N : ℝ)⁻¹) l (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hkR)
    have h' : Tendsto (fun N => ((k N - 1 : ℕ) : ℝ) / (k N : ℝ)) l (𝓝 (1 - 0)) := by
      apply h.congr'
      filter_upwards [hkpos] with N hN
      have hk0 : (k N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
      rw [Nat.cast_sub hN]
      simp only [Nat.cast_one]
      field_simp
    simpa only [sub_zero] using h'
  have hlower_lim : Tendsto (fun N => z (k N - 1) / (k N : ℝ)) l (𝓝 1) := by
    have h := (hzratio.comp hkm).mul hmquot
    simpa only [one_mul] using h.congr' (by
      filter_upwards [hk.eventually (eventually_gt_atTop 1)] with N hN
      have hNpos : 0 < k N := zero_lt_one.trans hN
      have hk0 : (k N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hNpos)
      have hm0 : ((k N - 1 : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (Nat.sub_pos_of_lt hN))
      simp only [Function.comp_apply]
      field_simp)
  have hupper_lim : Tendsto (fun N => z (k N) / (k N : ℝ)) l (𝓝 1) := hzratio.comp hk
  have hyk : Tendsto (fun N => y N / (k N : ℝ)) l (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim
    · filter_upwards [hlower, hkpos] with N hN hNpos
      exact div_le_div_of_nonneg_right hN (Nat.cast_nonneg (k N))
    · exact Eventually.of_forall fun N =>
        div_le_div_of_nonneg_right (hupper N) (Nat.cast_nonneg (k N))
  have hinv := hyk.inv₀ one_ne_zero
  simpa only [inv_one, inv_div] using hinv

/-- Strict-subthreshold counts of a strictly increasing sequence with `z j / j → 1` are
asymptotic to the threshold, along any nontrivial filter on which the threshold tends to `∞`. -/
theorem tendsto_ncard_lt_div {ι : Type*} {l : Filter ι} [NeBot l] {z : ℕ → ℝ}
    (hmono : StrictMono z) (hzratio : Tendsto (fun j => z j / (j : ℝ)) atTop (𝓝 1))
    {y : ι → ℝ} (hy : Tendsto y l atTop) :
    Tendsto (fun N => ({j | z j < y N}.ncard : ℝ) / y N) l (𝓝 1) := by
  have hz := tendsto_atTop_of_ratio_one hzratio
  have hk := firstGe_tendsto_atTop hmono hz hy
  have hlower : ∀ᶠ N in l, z (firstGe z hz (y N) - 1) ≤ y N := by
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with N hN
    exact (firstGe_pred hz (y N) hN).le
  have h := tendsto_ratio_of_bracket hzratio hk (fun N => firstGe_spec hz (y N)) hlower
  apply h.congr
  intro N
  rw [lt_set_eq_Iio hmono hz (y N), Set.ncard_Iio_nat]

/-- Non-strict-subthreshold counts satisfy the same linear asymptotic inversion as strict counts. -/
theorem tendsto_ncard_le_div {ι : Type*} {l : Filter ι} [NeBot l] {z : ℕ → ℝ}
    (hmono : StrictMono z) (hzratio : Tendsto (fun j => z j / (j : ℝ)) atTop (𝓝 1))
    {y : ι → ℝ} (hy : Tendsto y l atTop) :
    Tendsto (fun N => ({j | z j ≤ y N}.ncard : ℝ) / y N) l (𝓝 1) := by
  have hz := tendsto_atTop_of_ratio_one hzratio
  have hk := firstGt_tendsto_atTop hmono hz hy
  have hlower : ∀ᶠ N in l, z (firstGt z hz (y N) - 1) ≤ y N := by
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with N hN
    exact firstGt_pred hz (y N) hN
  have h := tendsto_ratio_of_bracket hzratio hk (fun N => (firstGt_spec hz (y N)).le) hlower
  apply h.congr
  intro N
  rw [le_set_eq_Iio hmono hz (y N), Set.ncard_Iio_nat]

/-- If `z` is strictly increasing and divergent and `y` is not one of its values, then all
sufficiently nearby thresholds have exactly the same finite strict-subthreshold count as `y`. -/
theorem eventually_ncard_lt_eq {ι : Type*} {l : Filter ι} [NeBot l] {z : ℕ → ℝ}
    (hmono : StrictMono z) (hz : Tendsto z atTop atTop) {y : ι → ℝ} {c : ℝ}
    (hy : Tendsto y l (𝓝 c)) (hc : c ∉ Set.range z) :
    ∀ᶠ N in l, {j | z j < y N}.ncard = {j | z j < c}.ncard := by
  let k := firstGe z hz c
  have hck : c ≤ z k := firstGe_spec hz c
  have hclt : c < z k := lt_of_le_of_ne hck (fun h => hc ⟨k, h.symm⟩)
  by_cases hk : k = 0
  · have hev : ∀ᶠ N in l, y N < z k := hy.eventually (Iio_mem_nhds hclt)
    filter_upwards [hev] with N hN
    have hfind : firstGe z hz (y N) = k := by
      apply (Nat.find_eq_iff (exists_ge hz (y N))).2
      refine ⟨hN.le, ?_⟩
      intro j hj
      rw [hk] at hj
      exact (Nat.not_lt_zero j hj).elim
    rw [lt_set_eq_Iio hmono hz, lt_set_eq_Iio hmono hz, Set.ncard_Iio_nat,
      Set.ncard_Iio_nat, hfind]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hpred : z (k - 1) < c := firstGe_pred hz c hkpos
    have hev1 : ∀ᶠ N in l, y N < z k := hy.eventually (Iio_mem_nhds hclt)
    have hev2 : ∀ᶠ N in l, z (k - 1) < y N := hy.eventually (Ioi_mem_nhds hpred)
    filter_upwards [hev1, hev2] with N hN hNpred
    have hfind : firstGe z hz (y N) = k := by
      apply (Nat.find_eq_iff (exists_ge hz (y N))).2
      refine ⟨hN.le, ?_⟩
      intro j hj
      have hjk : j ≤ k - 1 := Nat.le_pred_of_lt hj
      exact (not_le_of_gt (hNpred.trans_le' (hmono.monotone hjk)))
    rw [lt_set_eq_Iio hmono hz, lt_set_eq_Iio hmono hz, Set.ncard_Iio_nat,
      Set.ncard_Iio_nat, hfind]

end ChaseEscape.Inversion
