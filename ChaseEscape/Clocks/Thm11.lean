module

public import ChaseEscape.Clocks.Race
public import ChaseEscape.Clocks.Merge
public import ChaseEscape.Chain.Basic

/-! The finite path law of the clock merge. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ChaseEscape.Clocks

open K1 K2 K3

private def infect (x : State) : State := (S x - 1, I x + 1, R x)
private def recover (x : State) : State := (S x, I x - 1, R x + 1)
private def deathRate (lam : ℝ) (x : State) : ℝ := lam * S x
private def birthRate (x : State) : ℝ := R x

private def deathWins (lam : ℝ) (x : State) (ω : ClockSpace) : Prop :=
  birthRate x / deathRate lam x * ω.1 0 < ω.2 0

open Classical in
private noncomputable def advance (lam : ℝ) (x : State) (ω : ClockSpace) :
    State × ClockSpace :=
  if Absorbed x then (x, ω)
  else if deathWins lam x ω then (infect x, advanceLeft (birthRate x / deathRate lam x) ω)
  else (recover x, advanceRight (deathRate lam x / birthRate x) ω)

private def wordEvent (lam : ℝ) : ℕ → State → (ℕ → State) → Set ClockSpace
  | 0, x, w => { _ω | x = w 0 }
  | n + 1, x, w => {ω | x = w 0 ∧
      (advance lam x ω).2 ∈ wordEvent lam n (advance lam x ω).1 (fun m => w (m + 1))}

private lemma measurable_deathWins (lam : ℝ) (x : State) :
    MeasurableSet {ω | deathWins lam x ω} :=
  measurableSet_lt ((measurable_pi_apply 0).comp measurable_fst |>.const_mul _)
    ((measurable_pi_apply 0).comp measurable_snd)

private lemma measurable_wordEvent (lam : ℝ) (n : ℕ) (x : State) (w : ℕ → State) :
    MeasurableSet (wordEvent lam n x w) := by
  induction n generalizing x w with
  | zero => exact MeasurableSet.const _
  | succ n ih =>
    by_cases h : Absorbed x
    · have he : wordEvent lam (n + 1) x w = {ω | x = w 0} ∩
          wordEvent lam n x (fun m => w (m + 1)) := by
        ext ω
        simp [wordEvent, advance, h]
      rw [he]
      exact (MeasurableSet.const _).inter (ih x _)
    · have he : wordEvent lam (n + 1) x w = {ω | x = w 0} ∩
          (({ω | deathWins lam x ω} ∩
              advanceLeft (birthRate x / deathRate lam x) ⁻¹'
                wordEvent lam n (infect x) (fun m => w (m + 1))) ∪
           ({ω | deathWins lam x ω}ᶜ ∩
              advanceRight (deathRate lam x / birthRate x) ⁻¹'
                wordEvent lam n (recover x) (fun m => w (m + 1)))) := by
        ext ω
        by_cases hw : deathWins lam x ω <;> simp [wordEvent, advance, h, hw]
      rw [he]
      exact (MeasurableSet.const _).inter <|
        ((measurable_deathWins lam x).inter ((ih _ _).preimage (measurable_advanceLeft _))).union
        ((measurable_deathWins lam x).compl.inter ((ih _ _).preimage (measurable_advanceRight _)))

private lemma wordEvent_empty {lam : ℝ} {n : ℕ} {x : State} {w : ℕ → State} (h : x ≠ w 0) :
    wordEvent lam n x w = ∅ := by
  cases n <;> ext ω <;> simp [wordEvent, h]

private lemma rates_pos {lam : ℝ} (hlam : 0 < lam) {x : State} (hx : ¬ Absorbed x)
    (hr : 0 < R x) : 0 < deathRate lam x ∧ 0 < birthRate x := by
  have hs : 0 < S x := Nat.pos_of_ne_zero fun hz => hx (Or.inl hz)
  exact ⟨mul_pos hlam (Nat.cast_pos.mpr hs), Nat.cast_pos.mpr hr⟩

private lemma not_deathWins {lam : ℝ} {x : State} {ω : ClockSpace}
    (ha : 0 < deathRate lam x) (hb : 0 < birthRate x) :
    ¬ deathWins lam x ω ↔ deathRate lam x / birthRate x * ω.2 0 ≤ ω.1 0 := by
  rw [deathWins, not_lt, div_mul_eq_mul_div, le_div_iff₀ ha, div_mul_eq_mul_div,
    div_le_iff₀ hb, mul_comm (ω.2 0), mul_comm (ω.1 0)]

private lemma step_active {lam : ℝ} (hlam : 0 < lam) {x : State} (hx : ¬ Absorbed x)
    (hr : 0 < R x) (y : State) :
    step lam x y =
      if y = infect x then ENNReal.ofReal (deathRate lam x / (deathRate lam x + birthRate x))
      else if y = recover x then ENNReal.ofReal (birthRate x / (deathRate lam x + birthRate x))
      else 0 := by
  obtain ⟨ha, hb⟩ := rates_pos hlam hx hr
  have hpos : 0 < lam ∧ 0 < S x ∧ 0 < I x :=
    ⟨hlam, Nat.pos_of_ne_zero (fun h => hx (Or.inl h)),
      Nat.pos_of_ne_zero (fun h => hx (Or.inr h))⟩
  have hne : infect x ≠ recover x := by
    intro he
    have := congrArg R he
    simp [infect, recover, R] at this
  have hc : 1 - pInf lam x = birthRate x / (deathRate lam x + birthRate x) := by
    change 1 - deathRate lam x / (deathRate lam x + birthRate x) = _
    field_simp [ne_of_gt (add_pos ha hb)]
    ring
  rw [step, dite_eq_left hpos, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ite_false, ite_true, coin,
    PMF.ofFintype_apply, hc]
  change ((if y = infect x then _ else 0) + (if y = recover x then _ else 0)) = _
  by_cases h : y = infect x
  · simp [h, hne, pInf, deathRate, birthRate]
  · simp [h]

private lemma one_div_rate_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / (1 + b / a) = a / (a + b) := by
  have h : 0 < 1 + b / a := by positivity
  field_simp [ha.ne', h.ne', (add_pos ha hb).ne']

private lemma prefix_prod_succ (lam : ℝ) (w : ℕ → State) (n : ℕ) :
    (∏ m ∈ Finset.range (n + 1), step lam (w m) (w (m + 1))) =
      step lam (w 0) (w 1) *
        ∏ m ∈ Finset.range n, step lam (w (m + 1)) (w (m + 1 + 1)) :=
  (Finset.prod_range_succ' _ _).trans (mul_comm _ _)

private lemma measure_wordEvent (lam : ℝ) (hlam : 0 < lam) (n : ℕ)
    (x : State) (hr : 0 < R x) (w : ℕ → State) :
    clockMeasure (wordEvent lam n x w) =
      (if x = w 0 then 1 else 0) * ∏ m ∈ Finset.range n, step lam (w m) (w (m + 1)) := by
  induction n generalizing x w with
  | zero =>
    by_cases h : x = w 0 <;> simp [wordEvent, h]
  | succ n ih =>
    by_cases he : x = w 0
    · rw [ite_eq_left he, one_mul, prefix_prod_succ, ← he]
      let v : ℕ → State := fun m => w (m + 1)
      change clockMeasure (wordEvent lam (n + 1) x w) =
        step lam x (v 0) * ∏ m ∈ Finset.range n, step lam (v m) (v (m + 1))
      by_cases hx : Absorbed x
      · have hset : wordEvent lam (n + 1) x w = wordEvent lam n x v := by
          ext ω
          simp [wordEvent, advance, hx, ← he, v]
        rw [hset, ih x hr v, Chain.step_eq_pure_of_absorbing (show Chain.Absorbing x from hx)]
        by_cases hv : x = v 0
        · simp only [PMF.pure_apply, ite_eq_left hv, ite_eq_left hv.symm]
        · simp only [PMF.pure_apply, ite_eq_right hv, ite_eq_right (Ne.symm hv)]
      · obtain ⟨ha, hb⟩ := rates_pos hlam hx hr
        let A : Set ClockSpace := {ω | deathWins lam x ω}
        let f := advanceLeft (birthRate x / deathRate lam x)
        let g := advanceRight (deathRate lam x / birthRate x)
        let L := f ⁻¹' wordEvent lam n (infect x) v
        let B := g ⁻¹' wordEvent lam n (recover x) v
        have hset : wordEvent lam (n + 1) x w = (L ∩ A) ∪ (B ∩ Aᶜ) := by
          ext ω
          by_cases hω : deathWins lam x ω <;>
            simp [wordEvent, advance, hx, ← he, hω, A, L, B, f, g, v]
        have hL : MeasurableSet L :=
          (measurable_wordEvent ..).preimage (measurable_advanceLeft _)
        have hB : MeasurableSet B :=
          (measurable_wordEvent ..).preimage (measurable_advanceRight _)
        have hleft : (clockMeasure.restrict A).map f =
            ENNReal.ofReal (deathRate lam x / (deathRate lam x + birthRate x)) • clockMeasure := by
          rw [← one_div_rate_ratio ha hb]
          exact advanceLeft_map (by positivity)
        have hright : (clockMeasure.restrict Aᶜ).map g =
            ENNReal.ofReal (birthRate x / (deathRate lam x + birthRate x)) • clockMeasure := by
          rw [add_comm, ← one_div_rate_ratio hb ha]
          have hA : Aᶜ = {ω | deathRate lam x / birthRate x * ω.2 0 ≤ ω.1 0} := by
            ext ω
            exact not_deathWins ha hb
          rw [hA]
          exact advanceRight_map (by positivity)
        have hd : Disjoint (L ∩ A) (B ∩ Aᶜ) :=
          disjoint_compl_right.mono inter_subset_right inter_subset_right
        rw [hset, measure_union hd (hB.inter (measurable_deathWins lam x).compl)]
        rw [← Measure.restrict_apply hL, ← Measure.restrict_apply hB]
        change (clockMeasure.restrict A) (f ⁻¹' _) + (clockMeasure.restrict Aᶜ) (g ⁻¹' _) = _
        rw [← Measure.map_apply (measurable_advanceLeft _) (measurable_wordEvent ..),
          ← Measure.map_apply (measurable_advanceRight _) (measurable_wordEvent ..)]
        rw [hleft, hright, Measure.smul_apply, Measure.smul_apply,
          ih (infect x) (by exact hr) v, ih (recover x) (by simp [recover, R]) v,
          step_active hlam hx hr, smul_eq_mul, smul_eq_mul]
        have hne : infect x ≠ recover x := by
          intro h
          have := congrArg R h
          simp [infect, recover, R] at this
        by_cases h₁ : v 0 = infect x
        · have h₂ : v 0 ≠ recover x := h₁.trans_ne hne
          simp only [ite_eq_left h₁, ite_eq_left h₁.symm, ite_eq_right (Ne.symm h₂),
            one_mul, zero_mul, mul_zero, add_zero]
        · by_cases h₂ : v 0 = recover x
          · simp only [ite_eq_right h₁, ite_eq_right (Ne.symm h₁), ite_eq_left h₂,
              ite_eq_left h₂.symm, zero_mul, mul_zero, one_mul, zero_add]
          · simp only [ite_eq_right h₁, ite_eq_right (Ne.symm h₁), ite_eq_right h₂,
              ite_eq_right (Ne.symm h₂), zero_mul, mul_zero, add_zero]
    · rw [wordEvent_empty he, measure_empty, ite_eq_right he, zero_mul]

-- Reverse the death coordinates below N and keep the unused coordinates above that range.
private def deathIndex (N n : ℕ) : ℕ := if n < N then N - (n + 1) else n

private lemma deathIndex_injective (N : ℕ) : Function.Injective (deathIndex N) := by
  intro i j h
  unfold deathIndex at h
  split at h <;> split at h <;> omega

private def ordered (N : ℕ) (ω : ClockSpace) : ClockSpace :=
  (fun n => ω.1 (deathIndex N n), ω.2)

private lemma ordered_preserves (N : ℕ) : MeasurePreserving (ordered N) clockMeasure clockMeasure := by
  let μ : Measure (ℕ → ℝ) := yuleMeasure 1
  let f : (ℕ → ℝ) → (ℕ → ℝ) := fun x n => x (deathIndex N n)
  have hf : Measurable f := measurable_pi_iff.mpr fun n => measurable_pi_apply (deathIndex N n)
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure μ := by unfold μ yuleMeasure; infer_instance
  have hi : iIndepFun (fun n (x : ℕ → ℝ) => x n) μ :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  have h : HasLaw f μ μ := (hi.precomp (deathIndex_injective N)).hasLaw_infinitePi
    (fun n => ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval _ _⟩) hf.aemeasurable
  exact (show MeasurePreserving f μ μ from ⟨hf, h.map_eq⟩).prod (MeasurePreserving.id μ)

private noncomputable def streamsAt (lam : ℝ) (N j k : ℕ) (t : ℝ)
    (ω : ClockSpace) : ClockSpace :=
  let a := lam * ((N - j : ℕ) : ℝ)
  let b := ((1 + k : ℕ) : ℝ)
  (cons (ω.1 (deathIndex N j) + a * (sigma lam N j ω - t))
      (fun n => ω.1 (deathIndex N (j + (n + 1)))),
    cons (ω.2 k + b * (rho k ω - t)) (fun n => ω.2 (k + (n + 1))))

private lemma streamsAt_zero (lam : ℝ) (N : ℕ) (ω : ClockSpace) :
    streamsAt lam N 0 0 0 ω = ordered N ω := by
  ext n <;> cases n <;> simp [streamsAt, ordered, cons, sigma_zero, rho_zero]

private lemma normalized_heads (lam : ℝ) {N j k : ℕ} (hj : j < N) (t : ℝ) (ω : ClockSpace)
    (ha : lam * ((N - j : ℕ) : ℝ) ≠ 0) :
    (streamsAt lam N j k t ω).1 0 =
      (lam * ((N - j : ℕ) : ℝ)) * (sigma lam N (j + 1) ω - t) ∧
    (streamsAt lam N j k t ω).2 0 =
      ((1 + k : ℕ) : ℝ) * (rho (k + 1) ω - t) := by
  have hj' : N - j = N - (j + 1) + 1 := by omega
  constructor
  · rw [sigma_succ lam hj]
    change ω.1 (deathIndex N j) + lam * ↑(N - j) * (sigma lam N j ω - t) = _
    rw [deathIndex, ite_eq_left hj]
    have he : lam * ((N - j : ℕ) : ℝ) = lam * (↑(N - (j + 1)) + 1) := by
      exact congrArg (fun n : ℕ => lam * (n : ℝ)) hj' |>.trans (by push_cast; rfl)
    rw [← he]
    have hc : (lam * ↑(N - j)) * (ω.1 (N - (j + 1)) / (lam * ↑(N - j))) =
        ω.1 (N - (j + 1)) := by rw [mul_comm, div_mul_cancel₀ _ ha]
    rw [mul_sub, mul_sub, mul_add, hc]
    ring
  · rw [rho_succ]
    change ω.2 k + ↑(1 + k) * (rho k ω - t) = _
    push_cast
    rw [add_comm (1 : ℝ) (k : ℝ)]
    field_simp
    ring

private lemma advance_left_streams (lam : ℝ) {N j k : ℕ} (hj : j < N) (t : ℝ)
    (ω : ClockSpace) (ha : lam * ((N - j : ℕ) : ℝ) ≠ 0) :
    advanceLeft (((1 + k : ℕ) : ℝ) / (lam * ((N - j : ℕ) : ℝ))) (streamsAt lam N j k t ω) =
      streamsAt lam N (j + 1) k (sigma lam N (j + 1) ω) ω := by
  obtain ⟨hd, _⟩ := normalized_heads lam hj t ω ha (k := k)
  apply Prod.ext
  · funext n
    cases n with
    | zero => simp [advanceLeft, streamsAt, tail, cons]
    | succ n => simp [advanceLeft, streamsAt, tail, cons, Nat.add_assoc, Nat.add_left_comm]
  · funext n
    cases n with
    | succ n => rfl
    | zero =>
      change (streamsAt lam N j k t ω).2 0 -
        (↑(1 + k) / (lam * ↑(N - j))) * (streamsAt lam N j k t ω).1 0 = _
      rw [hd]
      change _ = ω.2 k + ↑(1 + k) * (rho k ω - sigma lam N (j + 1) ω)
      change ω.2 k + ↑(1 + k) * (rho k ω - t) - _ = _
      rw [← mul_assoc (_ / _) _ _, div_mul_cancel₀ _ ha]
      ring

private lemma advance_right_streams (lam : ℝ) {N j k : ℕ} (hj : j < N) (t : ℝ)
    (ω : ClockSpace) (ha : lam * ((N - j : ℕ) : ℝ) ≠ 0) :
    advanceRight ((lam * ((N - j : ℕ) : ℝ)) / ((1 + k : ℕ) : ℝ)) (streamsAt lam N j k t ω) =
      streamsAt lam N j (k + 1) (rho (k + 1) ω) ω := by
  obtain ⟨_, hb⟩ := normalized_heads lam hj t ω ha (k := k)
  apply Prod.ext
  · funext n
    cases n with
    | succ n => rfl
    | zero =>
      change (streamsAt lam N j k t ω).1 0 -
        (lam * ↑(N - j) / ↑(1 + k)) * (streamsAt lam N j k t ω).2 0 = _
      rw [hb]
      change _ = ω.1 (deathIndex N j) + lam * ↑(N - j) * (sigma lam N j ω - rho (k + 1) ω)
      change ω.1 (deathIndex N j) + lam * ↑(N - j) * (sigma lam N j ω - t) - _ = _
      rw [← mul_assoc (_ / _) _ _, div_mul_cancel₀ _ (by positivity)]
      ring
  · funext n
    cases n with
    | zero => simp [advanceRight, streamsAt, tail, cons]
    | succ n => simp [advanceRight, streamsAt, tail, cons, Nat.add_assoc, Nat.add_left_comm]

private lemma advance_matches (lam : ℝ) (hlam : 0 < lam) (N m : ℕ) (ω : ClockSpace) (t : ℝ) :
    let u := augmentedPath lam N m ω
    let u' := augmentedPath lam N (m + 1) ω
    ∃ t', advance lam u.1 (streamsAt lam N u.2.1 u.2.2 t ω) =
      (u'.1, streamsAt lam N u'.2.1 u'.2.2 t' ω) := by
  dsimp only
  rw [augmentedPath_succ]
  have hi := augmentedPath_invariant lam N m ω
  generalize augmentedPath lam N m ω = u at hi ⊢
  obtain ⟨x, j, k⟩ := u
  obtain ⟨hj, _, _, hx, _⟩ := hi
  change x = (N - j, 1 + j - k, 1 + k) at hx
  by_cases hab : Absorbed x
  · exact ⟨t, by rw [mergeStep_eq_of_absorbed lam N ω _ hab, advance, ite_eq_left hab]⟩
  have hj' : j < N := by
    have hs : S x ≠ 0 := fun h => hab (Or.inl h)
    rw [hx] at hs
    change N - j ≠ 0 at hs
    omega
  obtain ⟨ha, hb⟩ := rates_pos hlam hab (by rw [hx]; change 0 < 1 + k; omega)
  have hea : deathRate lam x = lam * ((N - j : ℕ) : ℝ) := by rw [hx]; rfl
  have heb : birthRate x = ((1 + k : ℕ) : ℝ) := by rw [hx]; rfl
  let z := streamsAt lam N j k t ω
  obtain ⟨hd, hr⟩ := normalized_heads lam hj' t ω (hea ▸ ha.ne') (k := k)
  change z.1 0 = _ at hd
  change z.2 0 = _ at hr
  rw [← hea] at hd
  rw [← heb] at hr
  have hwin : deathWins lam x z ↔ sigma lam N (j + 1) ω < rho (k + 1) ω := by
    rw [deathWins, hd, hr, ← mul_assoc (_ / _) _ _, div_mul_cancel₀ _ ha.ne',
      mul_lt_mul_iff_right₀ hb, sub_lt_sub_iff_right]
  change ∃ t', advance lam x z = _
  rw [advance, ite_eq_right hab]
  obtain ⟨s, i, r⟩ := x
  change ¬ (s = 0 ∨ i = 0) at hab
  by_cases hw : sigma lam N (j + 1) ω < rho (k + 1) ω
  · refine ⟨sigma lam N (j + 1) ω, ?_⟩
    rw [ite_eq_left (hwin.mpr hw)]
    simp only [mergeStep, ite_eq_right hab, ite_eq_left hw]
    rw [hea, heb]
    exact congrArg (Prod.mk _) (advance_left_streams lam hj' t ω (hea ▸ ha.ne'))
  · refine ⟨rho (k + 1) ω, ?_⟩
    rw [ite_eq_right (hwin.not.mpr hw)]
    simp only [mergeStep, ite_eq_right hab, ite_eq_right hw]
    rw [hea, heb]
    exact congrArg (Prod.mk _) (advance_right_streams lam hj' t ω (hea ▸ ha.ne'))

private lemma wordEvent_matches (lam : ℝ) (hlam : 0 < lam) (N : ℕ) (ω : ClockSpace)
    (n m : ℕ) (t : ℝ) (w : ℕ → State) :
    let u := augmentedPath lam N m ω
    streamsAt lam N u.2.1 u.2.2 t ω ∈ wordEvent lam n u.1 w ↔
      ∀ l ≤ n, mergePath lam N (m + l) ω = w l := by
  induction n generalizing m t w with
  | zero =>
    simp [wordEvent, augmentedPath_state]
  | succ n ih =>
    obtain ⟨t', ht⟩ := advance_matches lam hlam N m ω t
    change advance lam (augmentedPath lam N m ω).1
      (streamsAt lam N (augmentedPath lam N m ω).2.1 (augmentedPath lam N m ω).2.2 t ω) = _ at ht
    dsimp only
    simp only [wordEvent, mem_ofPred_eq]
    rw [ht]
    have hn' := ih (m + 1) t' (fun l => w (l + 1))
    dsimp only at hn'
    rw [hn', augmentedPath_state]
    constructor
    · rintro ⟨h0, hn⟩ l hl
      cases l with
      | zero => exact h0
      | succ l => simpa only [Nat.add_assoc, Nat.add_comm 1 l] using hn l (Nat.le_of_succ_le_succ hl)
    · intro h
      exact ⟨h 0 (Nat.zero_le _), fun l hl => by
        simpa only [Nat.add_assoc, Nat.add_comm 1 l] using h (l + 1) (Nat.succ_le_succ hl)⟩

/-- The probability of a padded merge path is the product of the jump-chain transition
probabilities along that path. -/
theorem theorem1_1_proof (lam : ℝ) (h0 : 0 < lam) (N : ℕ) (_hN : 1 ≤ N) (w : ℕ → State) :
    clockMeasure {ω | ∀ n ≤ 2 * N, mergePath lam N n ω = w n} =
      (if w 0 = (N, 1, 1) then 1 else 0) *
        ∏ n ∈ Finset.range (2 * N), step lam (w n) (w (n + 1)) := by
  have hset : {ω | ∀ n ≤ 2 * N, mergePath lam N n ω = w n} =
      ordered N ⁻¹' wordEvent lam (2 * N) (N, 1, 1) w := by
    ext ω
    have h := wordEvent_matches lam h0 N ω (2 * N) 0 0 w
    change streamsAt lam N 0 0 0 ω ∈ wordEvent lam (2 * N) (N, 1, 1) w ↔ _ at h
    change (∀ n ≤ 2 * N, mergePath lam N n ω = w n) ↔
      ordered N ω ∈ wordEvent lam (2 * N) (N, 1, 1) w
    simpa only [streamsAt_zero, Nat.zero_add] using h.symm
  rw [hset, ← Measure.map_apply (ordered_preserves N).measurable (measurable_wordEvent ..),
    (ordered_preserves N).map_eq, measure_wordEvent lam h0 _ _ (by change 0 < 1; decide)]
  by_cases h : w 0 = (N, 1, 1)
  · simp only [ite_eq_left h, ite_eq_left h.symm]
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]

end ChaseEscape.Clocks
