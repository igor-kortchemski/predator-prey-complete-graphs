module

public import ChaseEscape.Clocks.Thm11
public import ChaseEscape.Chain.Observables

/-! Transfer of the terminal clock-merge law to the terminal jump-chain law. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ChaseEscape.K4

open ChaseEscape Clocks K1

/-- The mass of a finite path under the embedded jump chain, including the initial-state test. -/
private noncomputable def pathMass (lam : ℝ) (x : State) (n : ℕ)
    (w : Fin (n + 1) → State) : ℝ≥0∞ :=
  (if w 0 = x then 1 else 0) * ∏ i : Fin n, step lam (w i.castSucc) (w i.succ)

/-- A finite path, extended by its final state so that Theorem 1.1 applies to it. -/
private noncomputable def extendPath (n : ℕ) (w : Fin (n + 1) → State) (k : ℕ) : State :=
  if h : k < n + 1 then w ⟨k, h⟩ else w (Fin.last n)

private lemma extendPath_apply {n k : ℕ} (w : Fin (n + 1) → State) (hk : k ≤ n) :
    extendPath n w k = w ⟨k, Nat.lt_succ_of_le hk⟩ := by
  simp [extendPath, Nat.lt_succ_of_le hk]

private lemma pathMass_snoc (lam : ℝ) (x : State) (n : ℕ) (z : State)
    (w : Fin (n + 1) → State) :
    pathMass lam x (n + 1) (Fin.snoc w z) =
      pathMass lam x n w * step lam (w (Fin.last n)) z := by
  have hs (i : Fin n) : (Fin.snoc w z : Fin (n + 2) → State) i.castSucc.succ = w i.succ := by
    rw [show i.castSucc.succ = i.succ.castSucc by rfl, Fin.snoc_castSucc]
  simp [pathMass, Fin.prod_univ_castSucc, hs]

/-- The PMF of an iterated chain is the sum of the masses of its finite paths. -/
private lemma stepIter_apply_eq_pathSum (lam : ℝ) (n : ℕ) (x y : State) :
    stepIter lam n x y = ∑' w : Fin (n + 1) → State,
      if w (Fin.last n) = y then pathMass lam x n w else 0 := by
  classical
  induction n generalizing x y with
  | zero =>
      rw [← (Equiv.funUnique (Fin 1) State).symm.tsum_eq
        (fun w : Fin 1 → State => if w (Fin.last 0) = y then pathMass lam x 0 w else 0)]
      simp [stepIter, pathMass, eq_comm]
  | succ n ih =>
      rw [stepIter, PMF.bind_apply]
      simp_rw [ih, ← ENNReal.tsum_mul_right]
      calc
        _ = ∑' (w : Fin (n + 1) → State) (z : State),
            (if w (Fin.last n) = z then pathMass lam x n w else 0) * step lam z y :=
          ENNReal.tsum_comm
        _ = ∑' w : Fin (n + 1) → State,
            pathMass lam x n w * step lam (w (Fin.last n)) y := by
          apply tsum_congr
          intro w
          rw [tsum_eq_single (w (Fin.last n))]
          · simp
          · intro z hz
            simp [Ne.symm hz]
        _ = ∑' (w : Fin (n + 1) → State) (z : State),
            if (Fin.snoc w z : Fin (n + 2) → State) (Fin.last (n + 1)) = y then
              pathMass lam x (n + 1) (Fin.snoc w z : Fin (n + 2) → State) else 0 := by
          apply tsum_congr
          intro w
          rw [tsum_eq_single y]
          · simp [pathMass_snoc]
          · intro z hz
            simp [Fin.snoc_last, hz]
        _ = ∑' (z : State) (w : Fin (n + 1) → State),
            if (Fin.snoc w z : Fin (n + 2) → State) (Fin.last (n + 1)) = y then
              pathMass lam x (n + 1) (Fin.snoc w z : Fin (n + 2) → State) else 0 :=
          ENNReal.tsum_comm
        _ = ∑' c : State × (Fin (n + 1) → State),
            if (Fin.snoc c.2 c.1 : Fin (n + 2) → State) (Fin.last (n + 1)) = y then
              pathMass lam x (n + 1) (Fin.snoc c.2 c.1 : Fin (n + 2) → State) else 0 :=
          ENNReal.tsum_prod.symm
        _ = _ := by
          exact (tsum_congr fun _ => rfl).trans
            ((Fin.snocEquiv (fun _ : Fin (n + 2) => State)).tsum_eq
              (fun w : Fin (n + 2) → State =>
                if w (Fin.last (n + 1)) = y then pathMass lam x (n + 1) w else 0))

/-- The event that the merge follows a prescribed finite path. -/
private def pathEvent (lam : ℝ) (N n : ℕ) (w : Fin (n + 1) → State) : Set ClockSpace :=
  {ω | ∀ k ≤ n, mergePath lam N k ω = extendPath n w k}

private lemma measurable_pathEvent (lam : ℝ) (N n : ℕ) (w : Fin (n + 1) → State) :
    MeasurableSet (pathEvent lam N n w) := by
  unfold pathEvent
  have hm (k : ℕ) : MeasurableSet {ω | k ≤ n → mergePath lam N k ω = extendPath n w k} := by
    by_cases hk : k ≤ n
    · simpa [hk] using measurableSet_eq_fun (measurable_mergePath lam N k) measurable_const
    · simp [hk]
  rw [show {ω | ∀ k ≤ n, mergePath lam N k ω = extendPath n w k} =
    ⋂ k, {ω | k ≤ n → mergePath lam N k ω = extendPath n w k} by ext; simp]
  exact MeasurableSet.iInter hm

private lemma measure_pathEvent (lam : ℝ) (hlam : 0 < lam) (N : ℕ) (hN : 1 ≤ N)
    (w : Fin (2 * N + 1) → State) :
    clockMeasure (pathEvent lam N (2 * N) w) = pathMass lam (N, 1, 1) (2 * N) w := by
  rw [pathEvent, theorem1_1_proof lam hlam N hN (extendPath (2 * N) w)]
  unfold pathMass
  have hzero : extendPath (2 * N) w 0 = w 0 := by
    rw [extendPath_apply _ (Nat.zero_le _)]
    congr 1
  have hprod :
      (∏ k ∈ Finset.range (2 * N),
        step lam (extendPath (2 * N) w k) (extendPath (2 * N) w (k + 1))) =
        ∏ i : Fin (2 * N), step lam (w i.castSucc) (w i.succ) := by
    rw [← Fin.prod_univ_eq_prod_range
      (fun k => step lam (extendPath (2 * N) w k) (extendPath (2 * N) w (k + 1))) (2 * N)]
    apply Finset.prod_congr rfl
    intro i _hi
    have hfirst : extendPath (2 * N) w i = w i.castSucc := by
      rw [extendPath_apply _ (Nat.le_of_lt i.isLt)]
      congr 1
    have hsecond : extendPath (2 * N) w (i + 1) = w i.succ := by
      rw [extendPath_apply _ (Nat.succ_le_of_lt i.isLt)]
      congr 1
    rw [hfirst, hsecond]
  rw [hzero, hprod]

/-- The finite paths ending at a specified terminal state. -/
private def terminalPathEvent (lam : ℝ) (N : ℕ) (x : State)
    (w : Fin (2 * N + 1) → State) : Set ClockSpace :=
  if w (Fin.last (2 * N)) = x then pathEvent lam N (2 * N) w else ∅

private lemma measurable_terminalPathEvent (lam : ℝ) (N : ℕ) (x : State)
    (w : Fin (2 * N + 1) → State) : MeasurableSet (terminalPathEvent lam N x w) := by
  unfold terminalPathEvent
  split_ifs
  · exact measurable_pathEvent lam N (2 * N) w
  · exact MeasurableSet.empty

private lemma terminalPathEvent_disjoint (lam : ℝ) (N : ℕ) (x : State) :
    Pairwise (Function.onFun Disjoint (terminalPathEvent lam N x)) := by
  intro w v hwv
  change Disjoint (terminalPathEvent lam N x w) (terminalPathEvent lam N x v)
  rw [Set.disjoint_left]
  intro ω hw hv
  apply hwv
  by_cases hwx : w (Fin.last (2 * N)) = x
  · by_cases hvx : v (Fin.last (2 * N)) = x
    · simp only [terminalPathEvent, ite_eq_left hwx, pathEvent, mem_ofPred_eq] at hw
      simp only [terminalPathEvent, ite_eq_left hvx, pathEvent, mem_ofPred_eq] at hv
      funext k
      have hw' := hw k (Nat.le_of_lt_succ k.isLt)
      have hv' := hv k (Nat.le_of_lt_succ k.isLt)
      rw [extendPath_apply _ (Nat.le_of_lt_succ k.isLt)] at hw' hv'
      calc
        w k = w ⟨k, k.isLt⟩ := by congr 1
        _ = mergePath lam N k ω := hw'.symm
        _ = v ⟨k, k.isLt⟩ := hv'
        _ = v k := by congr 1
    · simp [terminalPathEvent, hvx] at hv
  · simp [terminalPathEvent, hwx] at hw

private lemma iUnion_terminalPathEvent (lam : ℝ) (N : ℕ) (x : State) :
    ⋃ w, terminalPathEvent lam N x w = mergeFinal lam N ⁻¹' {x} := by
  ext ω
  constructor
  · intro hω
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hω
    by_cases hwx : w (Fin.last (2 * N)) = x
    · simp only [terminalPathEvent, ite_eq_left hwx, pathEvent, mem_ofPred_eq] at hw
      have hf := hw (2 * N) le_rfl
      rw [extendPath_apply _ le_rfl] at hf
      change mergePath lam N (2 * N) ω = x
      rw [hf]
      calc
        w ⟨2 * N, Nat.lt_succ_self _⟩ = w (Fin.last (2 * N)) := by congr 1
        _ = x := hwx
    · simp [terminalPathEvent, hwx] at hw
  · intro hω
    change mergePath lam N (2 * N) ω = x at hω
    let w : Fin (2 * N + 1) → State := fun k => mergePath lam N k ω
    have hwx : w (Fin.last (2 * N)) = x := by
      simpa only [w, mergeFinal, Fin.val_last] using hω
    apply Set.mem_iUnion.mpr
    refine ⟨w, ?_⟩
    simp only [terminalPathEvent, ite_eq_left hwx, pathEvent, mem_ofPred_eq]
    intro k hk
    rw [extendPath_apply _ hk]

private lemma mergeFinal_preimage_singleton (lam : ℝ) (hlam : 0 < lam) (N : ℕ) (hN : 1 ≤ N)
    (x : State) :
    clockMeasure (mergeFinal lam N ⁻¹' {x}) = ∑' w : Fin (2 * N + 1) → State,
      if w (Fin.last (2 * N)) = x then pathMass lam (N, 1, 1) (2 * N) w else 0 := by
  rw [← iUnion_terminalPathEvent, measure_iUnion (terminalPathEvent_disjoint lam N x)
    (measurable_terminalPathEvent lam N x)]
  apply tsum_congr
  intro w
  by_cases hw : w (Fin.last (2 * N)) = x
  · simp [terminalPathEvent, hw, measure_pathEvent lam hlam N hN]
  · simp [terminalPathEvent, hw]

/-- The terminal clock-merge state has the law of the terminal embedded-chain state. -/
theorem mergeFinal_map (lam : ℝ) (hlam : 0 < lam) (N : ℕ) (hN : 1 ≤ N) :
    clockMeasure.map (mergeFinal lam N) = (final lam N).toMeasure := by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (measurable_mergeFinal lam N) (MeasurableSet.singleton x),
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton x),
    mergeFinal_preimage_singleton lam hlam N hN, final]
  exact (stepIter_apply_eq_pathSum lam (2 * N) (N, 1, 1) x).symm

/-- Every final-state observable has the same law on the clock space as under `lawOf`. -/
theorem map_observable (lam : ℝ) (hlam : 0 < lam) (N : ℕ) (hN : 1 ≤ N) (f : State → ℝ) :
    clockMeasure.map (f ∘ mergeFinal lam N) = (lawOf lam N f : Measure ℝ) := by
  change clockMeasure.map (f ∘ mergeFinal lam N) = Measure.map f (final lam N).toMeasure
  rw [← Measure.map_map (measurable_of_countable f) (measurable_mergeFinal lam N),
    mergeFinal_map lam hlam N hN]

/-- The terminal state satisfies `HasLaw` for the final PMF. -/
theorem hasLaw_mergeFinal (lam : ℝ) (hlam : 0 < lam) (N : ℕ) (hN : 1 ≤ N) :
    HasLaw (mergeFinal lam N) (final lam N).toMeasure clockMeasure :=
  ⟨(measurable_mergeFinal lam N).aemeasurable, mergeFinal_map lam hlam N hN⟩

/-- Integration transfers from the terminal clock-merge state to `expect`. -/
theorem integral_mergeFinal (lam : ℝ) (hlam : 0 < lam) (N : ℕ) (hN : 1 ≤ N)
    (f : State → ℝ) :
    ∫ ω, f (mergeFinal lam N ω) ∂clockMeasure = expect lam N f := by
  exact (hasLaw_mergeFinal lam hlam N hN).integral_comp
    (measurable_of_countable f).aestronglyMeasurable

/-- Final-state probabilities agree with the corresponding clock-measure probabilities. -/
theorem prob_eq_clockMeasure (lam : ℝ) (hlam : 0 < lam) (N : ℕ) (hN : 1 ≤ N)
    (A : Set State) :
    prob lam N A = clockMeasure.real (mergeFinal lam N ⁻¹' A) := by
  change (final lam N).toMeasure.real A = _
  rw [← mergeFinal_map lam hlam N hN,
    map_measureReal_apply (measurable_mergeFinal lam N) MeasurableSet.of_discrete]

end ChaseEscape.K4
