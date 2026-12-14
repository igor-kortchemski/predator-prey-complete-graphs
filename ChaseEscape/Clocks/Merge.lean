module

public import ChaseEscape.Clocks.Streams
public import Mathlib.Order.Interval.Set.Nat

/-! The counters, absorption, and continuous-time interpretation of the clock merge. -/

@[expose] public section

open Set Filter
open ChaseEscape.K1

namespace ChaseEscape.K2

/-- State and counters after the prescribed number of merge iterations. -/
noncomputable def augmentedPath (lam : ℝ) (N n : ℕ) (ω : ClockSpace) : State × ℕ × ℕ :=
  (mergeStep lam N ω)^[n] ((N, 1, 1), 0, 0)

/-- The merge is absorbed once a susceptible or infected population vanishes. -/
def Absorbed (x : State) : Prop := S x = 0 ∨ I x = 0

/-- The state projected from the augmented path agrees with the path of the jump chain. -/
theorem augmentedPath_state (lam : ℝ) (N n : ℕ) (ω : ClockSpace) :
    (augmentedPath lam N n ω).1 = mergePath lam N n ω := rfl

/-- The augmented path advances by one application of the merge rule. -/
theorem augmentedPath_succ (lam : ℝ) (N n : ℕ) (ω : ClockSpace) :
    augmentedPath lam N (n + 1) ω = mergeStep lam N ω (augmentedPath lam N n ω) :=
  Function.iterate_succ_apply' _ _ _

/-- The two counters give all three populations and are bounded by elapsed steps. -/
theorem augmentedPath_invariant (lam : ℝ) (N n : ℕ) (ω : ClockSpace) :
    let x := augmentedPath lam N n ω
    let j := x.2.1
    let k := x.2.2
    j ≤ N ∧ k ≤ 1 + j ∧ j + k ≤ n ∧
      x.1 = (N - j, 1 + j - k, 1 + k) ∧ (¬ Absorbed x.1 → j + k = n) := by
  induction n with
  | zero => simp [augmentedPath]
  | succ n ih =>
    rw [augmentedPath_succ]
    generalize augmentedPath lam N n ω = a at ih ⊢
    obtain ⟨x, j, k⟩ := a
    dsimp only at ih
    obtain ⟨hj, hk, hn, rfl, hcount⟩ := ih
    by_cases ha : N - j = 0 ∨ 1 + j - k = 0
    · simp [mergeStep, Absorbed, S, I, hj, hk, ha, hn.trans (Nat.le_succ n)]
    · have hcount' := hcount ha
      by_cases h : sigma lam N (j + 1) ω < rho (k + 1) ω
      · simp only [mergeStep, ite_eq_right ha, ite_eq_left h]
        refine ⟨by omega, by omega, by omega, ?_, fun _ => by omega⟩
        simp only [Prod.mk.injEq, and_true]
        omega
      · simp only [mergeStep, ite_eq_right ha, ite_eq_right h]
        refine ⟨hj, by omega, by omega, ?_, fun _ => by omega⟩
        simp only [Prod.mk.injEq, true_and]
        omega

/-- A nonzero susceptible population guarantees that the next death index is in range. -/
theorem next_death_le (lam : ℝ) (N n : ℕ) (ω : ClockSpace)
    (hs : S (mergePath lam N n ω) ≠ 0) : (augmentedPath lam N n ω).2.1 + 1 ≤ N := by
  obtain ⟨hj, _, _, hx, _⟩ := augmentedPath_invariant lam N n ω
  rw [← augmentedPath_state, hx] at hs
  simp only [S] at hs
  omega

/-- The augmented state is fixed by the merge rule at absorption. -/
theorem mergeStep_eq_of_absorbed (lam : ℝ) (N : ℕ) (ω : ClockSpace)
    (x : State × ℕ × ℕ) (hx : Absorbed x.1) : mergeStep lam N ω x = x := by
  obtain ⟨⟨s, i, r⟩, j, k⟩ := x
  exact ite_eq_left hx

/-- Once absorption occurs, the augmented path remains constant. -/
theorem augmentedPath_eq_of_absorbed {lam : ℝ} {N n m : ℕ} {ω : ClockSpace}
    (hm : n ≤ m) (hn : Absorbed (mergePath lam N n ω)) :
    augmentedPath lam N m ω = augmentedPath lam N n ω := by
  rw [← augmentedPath_state] at hn
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc, augmentedPath_succ, ih (by omega), mergeStep_eq_of_absorbed _ _ _ _ hn]

/-- Every sample is absorbed by step 2N−1, including the initially absorbed case N = 0. -/
theorem absorbed_by (lam : ℝ) (N : ℕ) (ω : ClockSpace) :
    Absorbed (mergePath lam N (2 * N - 1) ω) := by
  by_contra hn
  rw [← augmentedPath_state] at hn
  obtain ⟨_, _, _, hx, hcount⟩ := augmentedPath_invariant lam N (2 * N - 1) ω
  have he := hcount hn
  rw [hx] at hn
  simp only [Absorbed, S, I, not_or] at hn
  omega

/-- First absorbing index of the discrete merge. -/
noncomputable def absorptionIndex (lam : ℝ) (N : ℕ) (ω : ClockSpace) : ℕ :=
  open Classical in
  Nat.find (show ∃ n, Absorbed (mergePath lam N n ω) from ⟨_, absorbed_by lam N ω⟩)

/-- The first absorbing index is absorbing. -/
theorem absorbed_at_index (lam : ℝ) (N : ℕ) (ω : ClockSpace) :
    Absorbed (mergePath lam N (absorptionIndex lam N ω) ω) := by
  classical
  unfold absorptionIndex
  exact Nat.find_spec (show ∃ n, Absorbed (mergePath lam N n ω) from
    ⟨_, absorbed_by lam N ω⟩)

/-- Any absorbing step bounds the first absorbing index. -/
theorem absorptionIndex_le {lam : ℝ} {N n : ℕ} {ω : ClockSpace}
    (h : Absorbed (mergePath lam N n ω)) : absorptionIndex lam N ω ≤ n := by
  classical
  unfold absorptionIndex
  exact Nat.find_min' _ h

/-- The padded path is the path with its index capped at absorption. -/
theorem mergePath_eq_min (lam : ℝ) (N n : ℕ) (ω : ClockSpace) :
    mergePath lam N n ω = mergePath lam N (min n (absorptionIndex lam N ω)) ω := by
  rcases le_total n (absorptionIndex lam N ω) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, ← augmentedPath_state, ← augmentedPath_state,
      augmentedPath_eq_of_absorbed h (absorbed_at_index lam N ω)]

/-- The stopped list includes the initial state and the first absorbing state. -/
noncomputable def stoppedPath (lam : ℝ) (N : ℕ) (ω : ClockSpace) : List State :=
  List.ofFn (fun n : Fin (absorptionIndex lam N ω + 1) => mergePath lam N n ω)

/-- The stopped list has one entry for each index through absorption. -/
theorem stoppedPath_length (lam : ℝ) (N : ℕ) (ω : ClockSpace) :
    (stoppedPath lam N ω).length = absorptionIndex lam N ω + 1 := by
  simp [stoppedPath]

/-- The stopped list recovers every padded state by capping the lookup index. -/
theorem stoppedPath_getElem (lam : ℝ) (N n : ℕ) (ω : ClockSpace) :
    let p := stoppedPath lam N ω
    p[min n (absorptionIndex lam N ω)]'(by rw [stoppedPath_length]; omega) =
      mergePath lam N n ω := by
  simp only [stoppedPath, List.getElem_ofFn]
  exact (mergePath_eq_min lam N n ω).symm

/-- The finite padded path determines the first absorption index. -/
theorem absorptionIndex_eq_of_padded_eq {lam : ℝ} {N : ℕ} {ω η : ClockSpace}
    (h : ∀ n ≤ 2 * N, mergePath lam N n ω = mergePath lam N n η) :
    absorptionIndex lam N ω = absorptionIndex lam N η := by
  have hb (ξ : ClockSpace) : absorptionIndex lam N ξ ≤ 2 * N :=
    (absorptionIndex_le (absorbed_by lam N ξ)).trans (Nat.sub_le _ _)
  apply le_antisymm
  · apply absorptionIndex_le
    rw [h _ (hb η)]
    exact absorbed_at_index lam N η
  · apply absorptionIndex_le
    rw [← h _ (hb ω)]
    exact absorbed_at_index lam N ω

/-- The finite padded path determines every entry of the stopped list. -/
theorem stoppedPath_eq_of_padded_eq {lam : ℝ} {N : ℕ} {ω η : ClockSpace}
    (h : ∀ n ≤ 2 * N, mergePath lam N n ω = mergePath lam N n η) :
    stoppedPath lam N ω = stoppedPath lam N η := by
  have hi := absorptionIndex_eq_of_padded_eq h
  have hb := absorptionIndex_le (absorbed_by lam N ω)
  apply List.ext_getElem
  · simp only [stoppedPath_length, hi]
  · intro n hn _
    rw [stoppedPath_length] at hn
    simp only [stoppedPath, List.getElem_ofFn]
    exact h n (by omega)

section Cutoffs

variable {lam : ℝ} {N : ℕ} {ω : ClockSpace}
local notation "D" => fun i => sigma lam N i ω
local notation "B" => fun i => rho i ω

private theorem death_cutoff (hD : StrictMonoOn D (Iic N)) {j : ℕ} (hj : j ≤ N)
    {t : ℝ} (hlo : D j ≤ t) (hhi : j < N → t < D (j + 1)) :
    sbar lam N t ω = j := by
  classical
  have he : (Finset.Icc 1 N).filter (fun i => D i ≤ t) = Finset.Icc 1 j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hi, hiN⟩, ht⟩
      refine ⟨hi, le_of_not_gt fun hij => ?_⟩
      exact (not_lt_of_ge ht) ((hhi (hij.trans_le hiN)).trans_le
        (hD.monotoneOn (by show j + 1 ≤ N; omega) hiN hij))
    · rintro ⟨hi, hij⟩
      exact ⟨⟨hi, hij.trans hj⟩, (hD.monotoneOn (hij.trans hj) hj hij).trans hlo⟩
  simp [sbar, he, Nat.card_Icc]

private theorem birth_cutoff (hB : StrictMono B) {k : ℕ} {t : ℝ}
    (hlo : B k ≤ t) (hhi : t < B (k + 1)) :
    rProc t ω = 1 + k := by
  have he : {i : ℕ | 1 ≤ i ∧ B i ≤ t} = Icc 1 k := by
    ext i
    simp only [mem_ofPred, mem_Icc]
    exact and_congr_right (fun _ => ⟨fun h => le_of_not_gt fun hk =>
      (not_lt_of_ge h) (hhi.trans_le (hB.monotone hk)), fun h => (hB.monotone h).trans hlo⟩)
  simp [rProc, he]

private theorem death_bracket (hD : StrictMonoOn D (Iic N)) {t : ℝ} (ht : 0 ≤ t) :
    let j := sbar lam N t ω
    j ≤ N ∧ D j ≤ t ∧ (j < N → t < D (j + 1)) := by
  classical
  let P (i : ℕ) := N < i ∨ t < D i
  have hex : ∃ i, P i := ⟨N + 1, Or.inl (Nat.lt_succ_self N)⟩
  have hp0 : ¬ P 0 := by simp [P, sigma_zero, not_lt_of_ge ht]
  have hpos : 0 < Nat.find hex := by
    by_contra! h
    exact hp0 (Nat.eq_zero_of_le_zero h ▸ Nat.find_spec hex)
  let j := Nat.find hex - 1
  have he : Nat.find hex = j + 1 := by dsimp [j]; omega
  have hlo : ¬ P j := Nat.find_min hex (by omega)
  have hhi : P (j + 1) := he ▸ Nat.find_spec hex
  simp only [P, not_or, not_lt] at hlo
  have hh (hj : j < N) : t < D (j + 1) := hhi.resolve_left (by omega)
  rw [death_cutoff hD hlo.1 hlo.2 hh]
  exact ⟨hlo.1, hlo.2, hh⟩

private theorem birth_bracket (hB : StrictMono B) (hdiv : Tendsto B atTop atTop)
    {t : ℝ} (ht : 0 ≤ t) :
    let k := rProc t ω - 1
    rProc t ω = 1 + k ∧ B k ≤ t ∧ t < B (k + 1) := by
  have hex : ∃ i, t < B i := by
    obtain ⟨b, hb⟩ := exists_gt t
    obtain ⟨i, hi⟩ := (tendsto_atTop.mp hdiv b).exists
    exact ⟨i, hb.trans_le hi⟩
  have hpos : 0 < Nat.find hex := by
    by_contra! h
    have hh := Nat.find_spec hex
    rw [Nat.eq_zero_of_le_zero h] at hh
    change t < rho 0 ω at hh
    rw [rho_zero] at hh
    exact (not_lt_of_ge ht) hh
  let k := Nat.find hex - 1
  have he : Nat.find hex = k + 1 := by dsimp [k]; omega
  have hlo : B k ≤ t := le_of_not_gt (Nat.find_min hex (by omega))
  have hhi : t < B (k + 1) := he ▸ Nat.find_spec hex
  rw [birth_cutoff hB hlo hhi]
  simpa only [Nat.add_comm 1 k, Nat.add_sub_cancel] using And.intro (show 1 + k = 1 + k from rfl) (And.intro hlo hhi)

/-- A valid death index has been reached exactly when its clock time has passed. -/
theorem le_sbar_iff (hlam : 0 < lam) (hω : Good lam N ω) {t : ℝ} (ht : 0 ≤ t)
    {i : ℕ} (hi : i ≤ N) : i ≤ sbar lam N t ω ↔ D i ≤ t := by
  have hD := sigma_strictMonoOn hlam N hω.death_pos
  obtain ⟨hj, hlo, hhi⟩ := death_bracket hD ht
  exact ⟨fun h => (hD.monotoneOn hi hj h).trans hlo, fun h => le_of_not_gt fun hlt =>
    (not_lt_of_ge h) ((hhi (hlt.trans_le hi)).trans_le
      (hD.monotoneOn (by show _ ≤ N; omega) hi hlt))⟩

/-- A birth index has been reached exactly when its clock time has passed. -/
theorem le_birthCount_iff (hω : Good lam N ω) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    k ≤ rProc t ω - 1 ↔ B k ≤ t := by
  have hB := rho_strictMono hω.birth_pos
  obtain ⟨_, hlo, hhi⟩ := birth_bracket hB hω.birth_tendsto ht
  exact ⟨fun h => (hB.monotone h).trans hlo, fun h => le_of_not_gt fun hlt =>
    (not_lt_of_ge h) (hhi.trans_le (hB.monotone hlt))⟩


/-- A crossing occurs when the corresponding birth precedes the death. -/
def Crosses (lam : ℝ) (N : ℕ) (ω : ClockSpace) (i : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ N ∧ rho i ω < sigma lam N i ω

/-- In the absence of a crossing the process stops at the last death. -/
theorem stopTime_of_no_crossing (h : ¬ ∃ i, Crosses lam N ω i) :
    stopTime lam N ω = D N := by
  unfold stopTime
  exact dite_eq_right h

/-- When a crossing exists, the process stops at its first birth epoch. -/
theorem stopTime_of_crossing (hlam : 0 < lam) (hω : Good lam N ω)
    (h : ∃ i, Crosses lam N ω i) :
    stopTime lam N ω = B (open Classical in Nat.find h) := by
  classical
  have hc : Crosses lam N ω (Nat.find h) := Nat.find_spec h
  have hD := sigma_strictMonoOn hlam N hω.death_pos
  have hlt : B (Nat.find h) < D N := hc.2.2.trans_le (hD.monotoneOn hc.2.1 (show N ≤ N from le_rfl) hc.2.1)
  unfold stopTime
  rw [dite_eq_left (show ∃ i, 1 ≤ i ∧ i ≤ N ∧ rho i ω < sigma lam N i ω from h)]
  rw [Nat.find_congr' (p := fun i => 1 ≤ i ∧ i ≤ N ∧ rho i ω < sigma lam N i ω)
    (q := Crosses lam N ω) (hq := h) (by intro i; rfl)]
  exact min_eq_right hlt.le

/-- The stopping time is nonnegative and at most the last death epoch. -/
theorem stopTime_bounds (hlam : 0 < lam) (hω : Good lam N ω) :
    0 ≤ stopTime lam N ω ∧ stopTime lam N ω ≤ D N := by
  classical
  have hD := sigma_strictMonoOn hlam N hω.death_pos
  have hB := rho_strictMono hω.birth_pos
  by_cases h : ∃ i, Crosses lam N ω i
  · rw [stopTime_of_crossing hlam hω h]
    have hc : Crosses lam N ω (Nat.find h) := Nat.find_spec h
    exact ⟨by simpa only [rho_zero] using hB.monotone (Nat.zero_le (Nat.find h)),
      (hc.2.2.trans_le (hD.monotoneOn hc.2.1 (show N ≤ N from le_rfl) hc.2.1)).le⟩
  · rw [stopTime_of_no_crossing h]
    exact ⟨by simpa only [sigma_zero] using
      hD.monotoneOn (Nat.zero_le N) (show N ≤ N from le_rfl) (Nat.zero_le N), le_rfl⟩

/-- The first crossing time is at most the birth epoch of any particular crossing. -/
theorem stopTime_le_of_crossing (hlam : 0 < lam) (hω : Good lam N ω)
    {i : ℕ} (hi : Crosses lam N ω i) : stopTime lam N ω ≤ B i := by
  classical
  have h : ∃ j, Crosses lam N ω j := ⟨i, hi⟩
  rw [stopTime_of_crossing hlam hω h]
  exact (rho_strictMono hω.birth_pos).monotone (Nat.find_min' h hi)

/-- Before stopping, susceptible and infected populations are both positive. -/
theorem counts_before (hlam : 0 < lam) (hω : Good lam N ω)
    {t : ℝ} (ht : 0 ≤ t) (hT : t < stopTime lam N ω) :
    sbar lam N t ω < N ∧ rProc t ω - 1 ≤ sbar lam N t ω := by
  have hj : sbar lam N t ω < N := by
    exact lt_of_not_ge fun hn => (not_le_of_gt (hT.trans_le (stopTime_bounds hlam hω).2))
      ((le_sbar_iff hlam hω ht le_rfl).mp hn)
  refine ⟨hj, le_of_not_gt fun hlt => ?_⟩
  let i := sbar lam N t ω + 1
  have hi : i ≤ N := hj
  have hb : B i ≤ t := (le_birthCount_iff hω ht i).mp hlt
  have hd : t < D i := lt_of_not_ge fun h => by
    have := (le_sbar_iff hlam hω ht hi).mpr h
    dsimp [i] at this
    omega
  exact (not_le_of_gt hT) ((stopTime_le_of_crossing hlam hω
    (i := i) ⟨by dsimp [i]; omega, hi, hb.trans_lt hd⟩).trans hb)

/-- At stopping, either the last death occurs or the births lead the deaths by one. -/
theorem counts_at_stop (hlam : 0 < lam) (hω : Good lam N ω) :
    let T := stopTime lam N ω
    let j := sbar lam N T ω
    let k := rProc T ω - 1
    j = N ∨ (j < N ∧ k = j + 1) := by
  classical
  have hD := sigma_strictMonoOn hlam N hω.death_pos
  have hB := rho_strictMono hω.birth_pos
  let T := stopTime lam N ω
  have ht := (stopTime_bounds hlam hω).1
  by_cases h : ∃ i, Crosses lam N ω i
  · let c := Nat.find h
    have hc : Crosses lam N ω c := Nat.find_spec h
    obtain ⟨hc0, hcN, hcross⟩ := hc
    have hTc : T = B c := stopTime_of_crossing hlam hω h
    have hprev : D (c - 1) ≤ T := by
      by_cases hc1 : c = 1
      · simpa only [hc1, Nat.sub_self, sigma_zero] using ht
      · have hn := Nat.find_min h (m := c - 1) (by omega : c - 1 < c)
        have hn' : ¬ Crosses lam N ω (c - 1) := hn
        have hle : D (c - 1) ≤ B (c - 1) :=
          le_of_not_gt fun hlt => hn' ⟨by omega, by omega, hlt⟩
        exact hle.trans ((hB.monotone (Nat.sub_le c 1)).trans_eq hTc.symm)
    have hj : sbar lam N T ω = c - 1 :=
      death_cutoff hD (by omega) hprev (fun _ => by
        have he : c - 1 + 1 = c := by omega
        rw [he, hTc]
        exact hcross)
    have hk : rProc T ω = 1 + c :=
      birth_cutoff hB hTc.ge (hTc.trans_lt (hB (Nat.lt_succ_self _)))
    change sbar lam N T ω = N ∨ _
    rw [hj, hk]
    exact Or.inr ⟨by omega, by omega⟩
  · have hT : T = D N := stopTime_of_no_crossing h
    exact Or.inl (death_cutoff hD le_rfl hT.ge (fun hn => (Nat.lt_irrefl _ hn).elim))

/-- The stopping time is the least nonnegative time at which the susceptible population
vanishes or the birth count exceeds the death count by exactly one. -/
theorem stopTime_isLeast (hlam : 0 < lam) (hω : Good lam N ω) :
    IsLeast {t : ℝ | 0 ≤ t ∧ (sN lam N t ω = 0 ∨ rProc t ω = sbar lam N t ω + 2)}
      (stopTime lam N ω) := by
  refine ⟨⟨(stopTime_bounds hlam hω).1, ?_⟩, ?_⟩
  · rcases counts_at_stop hlam hω with h | ⟨_, h⟩
    · exact Or.inl (by simp [sN, h])
    · exact Or.inr (by omega)
  · rintro t ⟨ht, ht'⟩
    apply le_of_not_gt
    intro hlt
    obtain ⟨hj, hk⟩ := counts_before hlam hω ht hlt
    dsimp [sN] at ht'
    omega

private theorem augmented_at_time (hlam : 0 < lam) (hω : Good lam N ω) {t : ℝ}
    (ht : 0 ≤ t) (hT : t ≤ stopTime lam N ω) :
    let j := sbar lam N t ω
    let k := rProc t ω - 1
    augmentedPath lam N (j + k) ω = ((N - j, 1 + j - k, 1 + k), j, k) := by
  let T := stopTime lam N ω
  have hD := sigma_strictMonoOn hlam N hω.death_pos
  have hB := rho_strictMono hω.birth_pos
  suffices H : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ T →
      ∀ j k : ℕ, j + k = n → sbar lam N t ω = j → rProc t ω = 1 + k →
      augmentedPath lam N n ω = ((N - j, 1 + j - k, 1 + k), j, k) by
    have hk : 1 ≤ rProc t ω := by unfold rProc; omega
    exact H _ t ht hT _ _ rfl rfl (by omega)
  intro n
  induction n with
  | zero =>
    intro t ht hT j k hn hj hk
    have hj0 : j = 0 := by omega
    have hk0 : k = 0 := by omega
    simp [hj0, hk0, augmentedPath]
  | succ n ih =>
    intro t ht hT j k hn hj hk
    obtain ⟨hjN, hjlo, hjhi⟩ := death_bracket hD ht
    obtain ⟨_, hklo, hkhi⟩ := birth_bracket hB hω.birth_tendsto ht
    rw [hj] at hjN hjlo hjhi
    rw [hk, show 1 + k - 1 = k by omega] at hklo hkhi
    rcases lt_trichotomy (rho k ω) (sigma lam N j ω) with hd | he | hb
    · have hjpos : 0 < j := by
        by_contra! h
        have hz : j = 0 := by omega
        have hnon := hB.monotone (Nat.zero_le k)
        rw [rho_zero] at hnon
        rw [hz, sigma_zero] at hd
        linarith
      let u := max (D (j - 1)) (B k)
      have hnext : j - 1 + 1 = j := by omega
      have hu_lt : u < D j := max_lt (hD (by show j - 1 ≤ N; omega) hjN (by omega)) hd
      have hu0 : 0 ≤ u := by
        have hp := hB.monotone (Nat.zero_le k)
        rw [rho_zero] at hp
        exact hp.trans (le_max_right _ _)
      have huT : u < T := hu_lt.trans_le (hjlo.trans hT)
      have hju : sbar lam N u ω = j - 1 :=
        death_cutoff hD (by omega) (le_max_left _ _) (fun _ => by simpa only [hnext])
      have hku : rProc u ω = 1 + k :=
        birth_cutoff hB (le_max_right _ _) ((hu_lt.trans_le hjlo).trans hkhi)
      have hprev := ih u hu0 huT.le (j - 1) k (by omega) hju hku
      obtain ⟨ha, hi⟩ := counts_before hlam hω hu0 huT
      rw [hju] at ha hi
      rw [hku] at hi
      rw [augmentedPath_succ, hprev]
      simp only [mergeStep, ite_eq_right (show ¬ (N - (j - 1) = 0 ∨ 1 + (j - 1) - k = 0)
        by omega), hnext, ite_eq_left (hjlo.trans_lt hkhi)]
      simp only [Prod.mk.injEq, and_true]
      omega
    · have hk0 : k = 0 := by
        by_contra h
        exact hω.no_ties j k (by omega) he.symm
      have hjpos : 0 < j := by omega
      have hp := hD (show 0 ≤ N by omega) hjN hjpos
      change sigma lam N 0 ω < sigma lam N j ω at hp
      rw [sigma_zero] at hp
      rw [hk0, rho_zero] at he
      linarith
    · have hkpos : 0 < k := by
        by_contra! h
        have hz : k = 0 := by omega
        have hnon := hD.monotoneOn (show 0 ≤ N by omega) hjN (Nat.zero_le j)
        rw [sigma_zero] at hnon
        rw [hz, rho_zero] at hb
        linarith
      have hjlt : j < N := by
        by_contra! h
        have he : j = N := by omega
        have hstop := (stopTime_bounds hlam hω).2
        rw [he] at hb
        exact (not_lt_of_ge ((hklo.trans hT).trans hstop)) hb
      let u := max (D j) (B (k - 1))
      have hnext : k - 1 + 1 = k := by omega
      have hu_lt : u < B k := max_lt hb (hB (by omega))
      have hu0 : 0 ≤ u := by
        have hp := hD.monotoneOn (show 0 ≤ N by omega) hjN (Nat.zero_le j)
        rw [sigma_zero] at hp
        exact hp.trans (le_max_left _ _)
      have huT : u < T := hu_lt.trans_le (hklo.trans hT)
      have hju : sbar lam N u ω = j :=
        death_cutoff hD hjN (le_max_left _ _) (fun h => (hu_lt.trans_le hklo).trans (hjhi h))
      have hku : rProc u ω = 1 + (k - 1) :=
        birth_cutoff hB (le_max_right _ _) (by simpa only [hnext])
      have hprev := ih u hu0 huT.le j (k - 1) (by omega) hju hku
      obtain ⟨ha, hi⟩ := counts_before hlam hω hu0 huT
      rw [hju] at ha hi
      rw [hku] at hi
      rw [augmentedPath_succ, hprev]
      simp only [mergeStep, ite_eq_right (show ¬ (N - j = 0 ∨ 1 + j - (k - 1) = 0)
        by omega), hnext, ite_eq_right (not_lt_of_ge (hklo.trans (hjhi hjlt).le))]
      simp only [Prod.mk.injEq, and_true, true_and]
      omega

/-- Up to and including absorption, the merged state is given by the two clock populations. -/
theorem mergePath_at_time (hlam : 0 < lam) (hω : Good lam N ω) {t : ℝ}
    (ht : 0 ≤ t) (hT : t ≤ stopTime lam N ω) :
    mergePath lam N (sbar lam N t ω + (rProc t ω - 1)) ω =
      (sN lam N t ω, N + 2 - sN lam N t ω - rProc t ω, rProc t ω) := by
  have h := augmented_at_time hlam hω ht hT
  rw [← augmentedPath_state, h]
  obtain ⟨hj, _, _⟩ := death_bracket (sigma_strictMonoOn hlam N hω.death_pos) ht
  have hk : 1 ≤ rProc t ω := by unfold rProc; omega
  change sbar lam N t ω ≤ N at hj
  change (N - sbar lam N t ω, 1 + sbar lam N t ω - (rProc t ω - 1), 1 + (rProc t ω - 1)) =
    (N - sbar lam N t ω, N + 2 - (N - sbar lam N t ω) - rProc t ω, rProc t ω)
  simp only [Prod.mk.injEq, true_and]
  omega

/-- The discrete first absorbing index counts exactly the jumps through the stopping time. -/
theorem absorptionIndex_eq_count (hlam : 0 < lam) (hω : Good lam N ω) :
    let T := stopTime lam N ω
    absorptionIndex lam N ω = sbar lam N T ω + (rProc T ω - 1) := by
  let T := stopTime lam N ω
  let n := sbar lam N T ω + (rProc T ω - 1)
  have ht : 0 ≤ T := (stopTime_bounds hlam hω).1
  have he := augmented_at_time hlam hω ht le_rfl
  have ha : Absorbed (mergePath lam N n ω) := by
    rw [← augmentedPath_state, he]
    rcases counts_at_stop hlam hω with hj | ⟨_, hk⟩
    · change sbar lam N T ω = N at hj
      exact Or.inl (by simp [S, hj])
    · change rProc T ω - 1 = sbar lam N T ω + 1 at hk
      exact Or.inr (by simp [I, hk, Nat.add_comm])
  have hle := absorptionIndex_le ha
  have hpad := augmentedPath_eq_of_absorbed hle (absorbed_at_index lam N ω)
  obtain ⟨_, _, hc, _, _⟩ := augmentedPath_invariant lam N (absorptionIndex lam N ω) ω
  rw [← hpad, he] at hc
  exact le_antisymm hle hc

/-- The final state is given by the two clock populations at the stopping time. -/
theorem mergeFinal_at_stop (hlam : 0 < lam) (hω : Good lam N ω) :
    let T := stopTime lam N ω
    mergeFinal lam N ω =
      (sN lam N T ω, N + 2 - sN lam N T ω - rProc T ω, rProc T ω) := by
  have hb : absorptionIndex lam N ω ≤ 2 * N :=
    (absorptionIndex_le (absorbed_by lam N ω)).trans (Nat.sub_le _ _)
  rw [mergeFinal, mergePath_eq_min, min_eq_right hb, absorptionIndex_eq_count hlam hω]
  exact mergePath_at_time hlam hω (stopTime_bounds hlam hω).1 le_rfl

end Cutoffs

end ChaseEscape.K2
