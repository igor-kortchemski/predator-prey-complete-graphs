module

public import ChaseEscape.Defs

/-!
# Bookkeeping for the embedded jump chain

This file proves the elementary invariants of the frozen jump chain, its absorption after at most
`2 * N - 1` jumps, and the bounds on its terminal states.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ChaseEscape.Chain

/-- A state is absorbing when there are no susceptible or no infected individuals. -/
def Absorbing (x : State) : Prop := S x = 0 ∨ I x = 0

/-- The basic invariant of a chain started at `(N, 1, 1)`. -/
def Invariant (N : ℕ) (x : State) : Prop :=
  S x + I x + R x = N + 2 ∧ 1 ≤ R x ∧ S x ≤ N ∧ 0 < S x + I x

/-- A decreasing energy for active states. Every non-absorbing jump decreases it by one. -/
def energy (x : State) : ℕ := 2 * S x + I x

/-- Every state reached in one step is one of the two transitions, or is the unchanged state when
the step is inactive. -/
theorem mem_support_step {lam : ℝ} {x y : State} (hy : y ∈ (step lam x).support) :
    (0 < lam ∧ 0 < S x ∧ 0 < I x ∧
      (y = (S x - 1, I x + 1, R x) ∨ y = (S x, I x - 1, R x + 1))) ∨
    (¬ (0 < lam ∧ 0 < S x ∧ 0 < I x) ∧ y = x) := by
  classical
  unfold step at hy
  by_cases h : 0 < lam ∧ 0 < S x ∧ 0 < I x
  · rw [dite_eq_left h] at hy
    left
    refine ⟨h.1, h.2.1, h.2.2, ?_⟩
    rw [PMF.support_map] at hy
    rcases hy with ⟨b, _, rfl⟩
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [dite_eq_right h, PMF.mem_support_pure_iff] at hy
    exact Or.inr ⟨h, hy⟩

/-- An absorbing state is a fixed point of `step`. -/
theorem step_eq_pure_of_absorbing {lam : ℝ} {x : State} (hx : Absorbing x) :
    step lam x = PMF.pure x := by
  unfold step
  by_cases h : 0 < lam ∧ 0 < S x ∧ 0 < I x
  · exfalso
    rcases hx with hS | hI
    · simp [hS] at h
    · simp [hI] at h
  · exact dite_eq_right h

/-- A state reached from an absorbing state is that same state. -/
theorem absorbing_of_mem_support_step {lam : ℝ} {x y : State} (hx : Absorbing x)
    (hy : y ∈ (step lam x).support) : Absorbing y := by
  rw [step_eq_pure_of_absorbing hx, PMF.mem_support_pure_iff] at hy
  simpa [hy] using hx

/-- The basic invariant is preserved by every one-step transition. -/
theorem invariant_of_mem_support_step {lam : ℝ} {N : ℕ} {x y : State}
    (hx : Invariant N x) (hy : y ∈ (step lam x).support) : Invariant N y := by
  rcases mem_support_step hy with h | h
  · rcases h with ⟨_hlam, hS, hI, h | h⟩
    · subst y
      unfold Invariant at *
      simp only [S, I, R] at *
      omega
    · subst y
      unfold Invariant at *
      simp only [S, I, R] at *
      omega
  · rwa [h.2]

/-- The initial state satisfies the basic invariant for every `N`. -/
theorem invariant_initial (N : ℕ) : Invariant N (N, 1, 1) := by
  unfold Invariant
  simp [S, I, R]

/-- Every state reached by `stepIter` from `(N, 1, 1)` satisfies the basic invariant. -/
theorem invariant_of_mem_support_stepIter {lam : ℝ} {N n : ℕ} {y : State}
    (hy : y ∈ (stepIter lam n (N, 1, 1)).support) : Invariant N y := by
  induction n generalizing y with
  | zero =>
      rw [stepIter, PMF.mem_support_pure_iff] at hy
      simpa [hy] using invariant_initial N
  | succ n ih =>
      rw [stepIter, PMF.mem_support_bind_iff] at hy
      rcases hy with ⟨x, hx, hy⟩
      exact invariant_of_mem_support_step (ih hx) hy

/-- Along a chain started with at least one susceptible individual, extinction by running out of
susceptibles has at least two infected individuals, and extinction by running out of infected
individuals has at least two recovered individuals. -/
theorem exit_bounds_of_mem_support_stepIter {lam : ℝ} {N n : ℕ} {y : State} (hN : 1 ≤ N)
    (hy : y ∈ (stepIter lam n (N, 1, 1)).support) :
    (S y = 0 → 2 ≤ I y) ∧ (I y = 0 → 2 ≤ R y) := by
  induction n generalizing y with
  | zero =>
      rw [stepIter, PMF.mem_support_pure_iff] at hy
      subst y
      simp only [S, I, R]
      omega
  | succ n ih =>
      rw [stepIter, PMF.mem_support_bind_iff] at hy
      rcases hy with ⟨x, hx, hy⟩
      have hx' := ih hx
      have hInv := invariant_of_mem_support_stepIter hx
      unfold Invariant at hInv
      rcases mem_support_step hy with h | h
      · rcases h with ⟨_hlam, hS, hI, h | h⟩
        · subst y
          simp only [S, I, R] at *
          omega
        · subst y
          simp only [S, I, R] at *
          omega
      · rw [h.2]
        exact hx'

/-- If all states in the support of a PMF are absorbing, binding it with `step` leaves it
unchanged. -/
theorem bind_step_eq_self_of_absorbing {lam : ℝ} (p : PMF State)
    (hp : ∀ x ∈ p.support, Absorbing x) : p.bind (step lam) = p := by
  calc
    p.bind (step lam) = p.bind PMF.pure := by
      apply PMF.ext
      intro y
      simp only [PMF.bind_apply]
      apply tsum_congr
      intro x
      by_cases hx : x ∈ p.support
      · rw [step_eq_pure_of_absorbing (hp x hx)]
      · have hx0 : p x = 0 := by simpa [PMF.mem_support_iff] using hx
        simp [hx0]
    _ = p := PMF.bind_pure p

/-- After an iteration whose whole support is absorbing, one further iteration has no effect. -/
theorem stepIter_succ_eq_of_absorbing {lam : ℝ} {n : ℕ} {x : State}
    (h : ∀ y ∈ (stepIter lam n x).support, Absorbing y) :
    stepIter lam (n + 1) x = stepIter lam n x := by
  exact bind_step_eq_self_of_absorbing _ h

/-- Either a state after `n` steps is absorbing, or its energy plus `n` is the initial energy. -/
theorem absorbing_or_energy_of_mem_support_stepIter {lam : ℝ} (hlam : 0 < lam) {N n : ℕ}
    {y : State} (hy : y ∈ (stepIter lam n (N, 1, 1)).support) :
    Absorbing y ∨ energy y + n = energy (N, 1, 1) := by
  induction n generalizing y with
  | zero =>
      right
      simp only [stepIter, PMF.mem_support_pure_iff] at hy
      simp [hy]
  | succ n ih =>
      rw [stepIter, PMF.mem_support_bind_iff] at hy
      rcases hy with ⟨x, hx, hy⟩
      rcases ih hx with hx | hx
      · exact Or.inl (absorbing_of_mem_support_step hx hy)
      · rcases mem_support_step hy with h | h
        · rcases h with ⟨_hlam, hS, hI, h | h⟩
          · right
            subst y
            unfold energy at *
            simp only [S, I, R] at *
            omega
          · right
            subst y
            unfold energy at *
            simp only [S, I, R] at *
            omega
        · have hxabs : Absorbing x := by
            by_cases hS : S x = 0
            · exact Or.inl hS
            · by_cases hI : I x = 0
              · exact Or.inr hI
              · exact False.elim (h.1 ⟨hlam, Nat.pos_of_ne_zero hS, Nat.pos_of_ne_zero hI⟩)
          rw [h.2]
          exact Or.inl hxabs

/-- Every state reached after `2 * N - 1` steps is absorbing. -/
theorem absorbing_of_mem_support_stepIter_two_mul_sub_one {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) {y : State} (hy : y ∈ (stepIter lam (2 * N - 1) (N, 1, 1)).support) :
    Absorbing y := by
  by_cases ha : Absorbing y
  · exact ha
  · have he := (absorbing_or_energy_of_mem_support_stepIter hlam hy).resolve_left ha
    have hS0 : S y ≠ 0 := fun h => ha (Or.inl h)
    have hI0 : I y ≠ 0 := fun h => ha (Or.inr h)
    unfold energy at he
    simp only [S, I] at he hS0 hI0
    have hS := Nat.pos_of_ne_zero hS0
    have hI := Nat.pos_of_ne_zero hI0
    omega

/-- Every state in the support of `final lam N` is absorbing. -/
theorem absorbing_of_mem_support_final {lam : ℝ} (hlam : 0 < lam) {N : ℕ} {y : State}
    (hy : y ∈ (final lam N).support) : Absorbing y := by
  by_cases ha : Absorbing y
  · exact ha
  · have he := (absorbing_or_energy_of_mem_support_stepIter hlam hy).resolve_left ha
    have hS0 : S y ≠ 0 := fun h => ha (Or.inl h)
    have hI0 : I y ≠ 0 := fun h => ha (Or.inr h)
    unfold energy at he
    simp only [S, I] at he hS0 hI0
    have hS := Nat.pos_of_ne_zero hS0
    have hI := Nat.pos_of_ne_zero hI0
    omega

/-- From `2 * N - 1` steps onward, the jump chain is constant and equal to `final`. -/
theorem stepIter_eq_final {lam : ℝ} (hlam : 0 < lam) {N m : ℕ} (hm : 2 * N - 1 ≤ m) :
    stepIter lam m (N, 1, 1) = final lam N := by
  induction m, hm using Nat.le_induction with
  | base =>
      calc
        stepIter lam (2 * N - 1) (N, 1, 1) =
            stepIter lam ((2 * N - 1) + 1) (N, 1, 1) :=
          (stepIter_succ_eq_of_absorbing fun y hy =>
            absorbing_of_mem_support_stepIter_two_mul_sub_one hlam N hy).symm
        _ = final lam N := by
          by_cases hN : N = 0
          · subst N
            exact stepIter_succ_eq_of_absorbing fun y hy =>
              absorbing_of_mem_support_stepIter_two_mul_sub_one hlam 0 hy
          · have h : (2 * N - 1) + 1 = 2 * N := by omega
            rw [h]
            rfl
  | succ m hm ih =>
      rw [stepIter_succ_eq_of_absorbing]
      · exact ih
      · intro y hy
        rw [ih] at hy
        exact absorbing_of_mem_support_final hlam hy

/-- The basic invariant holds on the support of `final`. -/
theorem invariant_of_mem_support_final {lam : ℝ} {N : ℕ} {y : State}
    (hy : y ∈ (final lam N).support) : Invariant N y :=
  invariant_of_mem_support_stepIter hy

/-- The infection count `N - S` and recovery count `R - 1` determine `I` by
`I = 1 + (N - S) - (R - 1)` on every reached state. -/
theorem stepIter_I_eq_infections_sub_recoveries {lam : ℝ} {N n : ℕ} {y : State}
    (hy : y ∈ (stepIter lam n (N, 1, 1)).support) :
    I y = 1 + (N - S y) - (R y - 1) := by
  have h := invariant_of_mem_support_stepIter hy
  unfold Invariant at h
  omega

/-- The terminal susceptible, infected, and recovered counts sum to `N + 2`. -/
theorem final_sum {lam : ℝ} {N : ℕ} {y : State} (hy : y ∈ (final lam N).support) :
    S y + I y + R y = N + 2 :=
  (invariant_of_mem_support_final hy).1

/-- The terminal susceptible count is at most `N`. -/
theorem final_S_le {lam : ℝ} {N : ℕ} {y : State} (hy : y ∈ (final lam N).support) : S y ≤ N :=
  (invariant_of_mem_support_final hy).2.2.1

/-- The terminal infected count is at most `N + 1`. -/
theorem final_I_le {lam : ℝ} {N : ℕ} {y : State} (hy : y ∈ (final lam N).support) :
    I y ≤ N + 1 := by
  have h := invariant_of_mem_support_final hy
  unfold Invariant at h
  omega

/-- The terminal recovered count is at most `N + 1`. -/
theorem final_R_le {lam : ℝ} {N : ℕ} {y : State} (hy : y ∈ (final lam N).support) :
    R y ≤ N + 1 := by
  have h := invariant_of_mem_support_final hy
  unfold Invariant at h
  omega

/-- The terminal state cannot have both zero susceptible and zero infected individuals. -/
theorem final_not_both_zero {lam : ℝ} {N : ℕ} {y : State}
    (hy : y ∈ (final lam N).support) : ¬ (S y = 0 ∧ I y = 0) := by
  have h := invariant_of_mem_support_final hy
  unfold Invariant at h
  omega

/-- On the extinction event `{S = 0}`, the terminal counts satisfy the paper's bounds. -/
theorem final_bounds_of_S_eq_zero {lam : ℝ} (_hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N)
    {y : State} (hy : y ∈ (final lam N).support) (hS : S y = 0) :
    2 ≤ I y ∧ I y ≤ N + 1 ∧ 1 ≤ R y ∧ R y ≤ N := by
  have h := invariant_of_mem_support_final hy
  have he := exit_bounds_of_mem_support_stepIter hN hy
  unfold Invariant at h
  have hI := he.1 hS
  omega

/-- Off the extinction event, the terminal state has no infected individuals and satisfies the
paper's bounds. -/
theorem final_bounds_of_S_ne_zero {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N)
    {y : State} (hy : y ∈ (final lam N).support) (hS : S y ≠ 0) :
    I y = 0 ∧ 2 ≤ R y ∧ R y ≤ N + 1 ∧ 1 ≤ S y := by
  have h := invariant_of_mem_support_final hy
  have ha := absorbing_of_mem_support_final hlam hy
  have he := exit_bounds_of_mem_support_stepIter hN hy
  unfold Invariant at h
  unfold Absorbing at ha
  have hI : I y = 0 := ha.resolve_left hS
  have hR := he.2 hI
  omega

/-- For `N = 1`, extinction is the first-step infection event and has mass `λ / (1 + λ)`. -/
theorem prob_Eext_one {lam : ℝ} (hlam : 0 < lam) :
    prob lam 1 Eext = lam / (1 + lam) := by
  have hstable : stepIter lam 1 (1, 1, 1) = final lam 1 :=
    stepIter_eq_final hlam (by decide)
  unfold prob finalLaw
  change ((final lam 1).toMeasure Eext).toReal = _
  rw [← hstable]
  rw [show stepIter lam 1 (1, 1, 1) = step lam (1, 1, 1) by simp [stepIter]]
  rw [PMF.toMeasure_apply_eq_toOuterMeasure]
  unfold step
  rw [dite_eq_left ⟨hlam, by decide, by decide⟩]
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype]
  simp [coin, Eext, S, I, R, pInf, add_comm]
  positivity

/-- For `N = 1`, the complementary exit event has mass `1 / (1 + λ)`. -/
theorem prob_compl_Eext_one {lam : ℝ} (hlam : 0 < lam) :
    prob lam 1 Eextᶜ = 1 / (1 + lam) := by
  unfold prob finalLaw
  change (final lam 1).toMeasure.real Eextᶜ = _
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  change 1 - prob lam 1 Eext = _
  rw [prob_Eext_one hlam]
  have h : (1 : ℝ) + lam ≠ 0 := by linarith
  field_simp
  ring

end ChaseEscape.Chain
