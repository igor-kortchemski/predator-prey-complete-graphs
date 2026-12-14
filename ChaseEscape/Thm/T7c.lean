module

public import ChaseEscape.Thm.T4
import ChaseEscape.Thm.T5Aux
import ChaseEscape.Thm.T6b
import ChaseEscape.Chain.Observables
import ChaseEscape.Prob.LawLpNeg
import ChaseEscape.Prob.LawLpTransfer
import Mathlib.Analysis.MeanInequalitiesPow

/-! The exact moment range for the supercritical infected deficit at absorption. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ChaseEscape.Thm

private noncomputable def deficit (lam : ℝ) (N : ℕ) (x : State) : ℝ :=
  ((N : ℝ) - I x) / Ex.uN lam N

private theorem threshold_iff {lam r : ℝ} (h1 : 1 < lam) :
    r < lam / (lam - 1) ↔ r * (1 - 1 / lam) < 1 := by
  have h0 := zero_lt_one.trans h1
  have he : 1 - 1 / lam = (lam - 1) / lam := by field_simp
  rw [he, ← mul_div_assoc, div_lt_one h0, lt_div_iff₀ (sub_pos.mpr h1)]

private theorem measurable_goodSurvivor (lam : ℝ) (N : ℕ) :
    Measurable (Em.goodSurvivor lam N) := by
  have hc (k : ℕ) : MeasurableSet (A2.crossing lam N k) :=
    measurableSet_lt (K1.measurable_rho k) (K1.measurable_sigma lam N k)
  have he : MeasurableSet (Est.earlyCrossingsFrom lam N 2) := by
    unfold Est.earlyCrossingsFrom A2.earlyCrossing
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      (hc k).inter (measurableSet_le measurable_const
        ((K1.measurable_rho N).sub (K1.measurable_rho k)))
  have hs : Measurable (Dn.survivor lam N) :=
    ((measurable_of_countable S).comp (K1.measurable_mergeFinal lam N)).comp
      (Cp.measurable_toClock lam)
  exact hs.indicator (((hc 1).preimage (Cp.measurable_toClock lam)).union
    (he.preimage (Cp.measurable_toClock lam))).compl

private theorem uN_zero {lam : ℝ} (h0 : 0 < lam) : Ex.uN lam 0 = 0 := by
  rw [Ex.uN, Nat.cast_zero, Real.zero_rpow (one_div_pos.mpr h0).ne']

private theorem scaled_survivor_bound {lam r : ℝ} (h1 : 1 < lam) (hr : 1 ≤ r)
    (hexp : r * (1 - 1 / lam) ≤ 1) :
    ∃ B, ∀ N, expect lam N (fun x => ((S x : ℝ) / Ex.uN lam N) ^ r) ≤ B := by
  have h0 := zero_lt_one.trans h1
  have hr0 := zero_lt_one.trans_le hr
  obtain ⟨C, hC, hdec⟩ := Em.moment_decomposition h0
  obtain ⟨K, hK⟩ := Em.uniform_W_moments h0 hr0
  have hB : 0 ≤ lam⁻¹ + max K 0 + C :=
    add_nonneg (add_nonneg (inv_nonneg.mpr h0.le) (le_max_right _ _)) hC.le
  refine ⟨lam⁻¹ + max K 0 + C, fun N => ?_⟩
  by_cases hN : N = 0
  · subst N
    simpa [uN_zero h0, Real.zero_rpow hr0.ne', expect] using hB
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hn0 := zero_lt_one.trans_le hn
  have hs : Em.scale lam N = 1 :=
    max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith))
  have hg : (∫ ω, (Em.goodSurvivor lam N ω : ℝ) ^ r ∂Cp.commonMeasure) ≤ max K 0 := by
    have hW := hK N
    rw [hs] at hW
    simp only [div_one] at hW
    have hle : ∀ᵐ ω ∂Cp.commonMeasure, (Em.goodSurvivor lam N ω : ℝ) ^ r ≤
        (Dn.W lam N (Dn.hN N) ω : ℝ) ^ r := by
      filter_upwards [Em.ae_goodSurvivor_le_W h0] with ω hω
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (hω N)) hr0.le
    refine le_trans (integral_mono_ae ?_ hW.1 hle) (hW.2.trans (le_max_left _ _))
    apply Integrable.mono' hW.1
    · exact ((measurable_of_countable (fun n : ℕ => (n : ℝ) ^ r)).comp
        (measurable_goodSurvivor lam N)).aestronglyMeasurable
    · filter_upwards [hle] with ω hω
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hω
  obtain ⟨ε, _, hε, hd⟩ := hdec N hN1 r hr0
  have hfirst : (N : ℝ) ^ r / (1 + lam * N) ≤ lam⁻¹ * (N : ℝ) ^ (r - 1) := by
    calc
      _ ≤ (N : ℝ) ^ r / (lam * N) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos h0 hn0) (by linarith)
      _ = _ := by rw [Real.rpow_sub_one hn0.ne']; ring
  have hraw : expect lam N (fun x => (S x : ℝ) ^ r) ≤
      (lam⁻¹ + max K 0 + C) * (N : ℝ) ^ (r - 1) := by
    rw [hd, add_mul, add_mul]
    exact add_le_add (add_le_add hfirst
      (hg.trans (le_mul_of_one_le_right (le_max_right _ _)
        (Real.one_le_rpow hn (sub_nonneg.mpr hr)))))
      (hε.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) hC.le))
  simp only [Ex.uN, expect, Real.div_rpow (Nat.cast_nonneg (S _)) (Real.rpow_nonneg hn0.le _),
    integral_div, ← Real.rpow_mul hn0.le]
  change expect lam N (fun x => (S x : ℝ) ^ r) / (N : ℝ) ^ (1 / lam * r) ≤ _
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hn0 _)).2
  exact hraw.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith [show r * (1 / lam) = 1 / lam * r by ring]))
    hB)

private noncomputable def coupledState (lam : ℝ) (N : ℕ) : Cp.Space → State :=
  mergeFinal lam N ∘ Cp.toClock lam

private theorem measurable_coupledState (lam : ℝ) (N : ℕ) :
    Measurable (coupledState lam N) :=
  (K1.measurable_mergeFinal lam N).comp (Cp.measurable_toClock lam)

private theorem map_coupledState {lam : ℝ} (h0 : 0 < lam) (N : ℕ) (f : State → ℝ) :
    Cp.commonMeasure.map (f ∘ coupledState lam N) = (lawOf lam N f : Measure ℝ) := by
  rw [← Measure.map_map (measurable_of_countable f) (measurable_coupledState lam N)]
  change (Cp.commonMeasure.map (mergeFinal lam N ∘ Cp.toClock lam)).map f = _
  rw [Cp.map_mergeFinal h0 N]
  rfl

private theorem coupled_integrable {lam : ℝ} (h0 : 0 < lam) (N : ℕ) (f : State → ℝ) :
    Integrable (f ∘ coupledState lam N) Cp.commonMeasure := by
  apply (integrable_map_measure (measurable_of_countable f).aestronglyMeasurable
    (measurable_coupledState lam N).aemeasurable).1
  change Integrable f (Cp.commonMeasure.map (mergeFinal lam N ∘ Cp.toClock lam))
  rw [Cp.map_mergeFinal h0 N]
  exact Chain.final_integrable f

private theorem coupled_expect {lam : ℝ} (h0 : 0 < lam) (N : ℕ) (f : State → ℝ) :
    (∫ ω, f (coupledState lam N ω) ∂Cp.commonMeasure) = expect lam N f := by
  rw [← integral_map (measurable_coupledState lam N).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable]
  change (∫ x, f x ∂Cp.commonMeasure.map (mergeFinal lam N ∘ Cp.toClock lam)) = _
  rw [Cp.map_mergeFinal h0 N]
  rfl

private theorem deficit_ae_limit {lam : ℝ} (h1 : 1 < lam) :
    ∀ᵐ ω ∂Cp.commonMeasure, Tendsto (fun N => deficit lam N (coupledState lam N ω))
      atTop (𝓝 (Cp.X ω / Cp.B ω ^ (1 / lam))) := by
  have h0 := zero_lt_one.trans h1
  filter_upwards [T3.ae_recovered_supercritical h1, Ex.ae_exit_supercritical h1] with ω hr he
  have ht := hr.sub (T3.const_div_pow_tendsto (one_div_pos.mpr h0) 2)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [he] with N he
  change (Ex.recovered lam N ω : ℝ) / Ex.uN lam N - 2 / Ex.uN lam N =
    ((N : ℝ) - Ex.infected lam N ω) / Ex.uN lam N
  have hc := congrArg (Nat.cast : ℕ → ℝ) (Ex.population lam N ω)
  rw [he, zero_add] at hc
  push_cast at hc
  rw [← sub_div]
  congr 1
  linarith

private theorem abs_sub_rpow_bound {a b c r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 1 ≤ r) :
    |a + b - c| ^ r ≤ (2 : ℝ) ^ (r - 1) * (a ^ r + b ^ r) + c ^ r := by
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow (⟨a, ha⟩ : ℝ≥0) ⟨b, hb⟩ hr
  have hab : (a + b) ^ r ≤ (2 : ℝ) ^ (r - 1) * (a ^ r + b ^ r) := by exact_mod_cast h
  have hr0 := zero_lt_one.trans_le hr
  have hmax : |a + b - c| ≤ max (a + b) c := by
    rw [abs_le]
    constructor
    · linarith [le_max_right (a + b) c]
    · linarith [le_max_left (a + b) c]
  refine (Real.rpow_le_rpow (abs_nonneg _) hmax hr0.le).trans ?_
  rcases max_choice (a + b) c with h | h
  · rw [h]
    exact hab.trans (le_add_of_nonneg_right (Real.rpow_nonneg hc _))
  · rw [h]
    exact le_add_of_nonneg_left (by positivity)

private theorem uniform_deficit_bound {lam r : ℝ} (h1 : 1 < lam) (hr : 1 ≤ r)
    (hrl : r < lam) (hrs : r < lam / (lam - 1)) :
    ∃ B, ∀ N, (∫ ω, |deficit lam N (coupledState lam N ω)| ^ r ∂Cp.commonMeasure) ≤ B := by
  have h0 := zero_lt_one.trans h1
  obtain ⟨BS, hBS⟩ := scaled_survivor_bound h1 hr ((threshold_iff h1).mp hrs).le
  have hR := ((theorem6_iii_lp_proof lam h1 r hr).2 hrl).2.2.2
  obtain ⟨BR, hBR⟩ := hR.bddAbove_range
  refine ⟨(2 : ℝ) ^ (r - 1) * (BR + BS) + 2 ^ r, fun N => ?_⟩
  let f : State → ℝ := fun x => (R x : ℝ) / Ex.uN lam N
  let g : State → ℝ := fun x => (S x : ℝ) / Ex.uN lam N
  let c : ℝ := 2 / Ex.uN lam N
  have hu : 0 ≤ Ex.uN lam N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hc : 0 ≤ c := div_nonneg (by norm_num) hu
  have hc2 : c ≤ 2 := by
    by_cases hN : N = 0
    · subst N
      simp [c, uN_zero h0]
    · have hn : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
      have hu1 : 1 ≤ Ex.uN lam N := Real.one_le_rpow hn (one_div_nonneg.mpr h0.le)
      exact div_le_self (by norm_num) hu1
  have hf (x : State) : 0 ≤ f x := div_nonneg (Nat.cast_nonneg _) hu
  have hg (x : State) : 0 ≤ g x := div_nonneg (Nat.cast_nonneg _) hu
  have hBR' : expect lam N (fun x => f x ^ r) ≤ BR := by
    have hmem := hBR (Set.mem_range_self N)
    change (∫ x, |x| ^ r ∂(lawOf lam N f : Measure ℝ)) ≤ BR at hmem
    change (∫ x, |x| ^ r ∂(finalLaw lam N : Measure State).map f) ≤ BR at hmem
    rw [integral_map (measurable_of_countable f).aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => |x| ^ r) _)] at hmem
    simpa only [abs_of_nonneg (hf _), expect] using hmem
  let b : State → ℝ := fun x => (2 : ℝ) ^ (r - 1) * (f x ^ r + g x ^ r) + c ^ r
  calc
    _ ≤ ∫ ω, b (coupledState lam N ω) ∂Cp.commonMeasure := by
      apply integral_mono (coupled_integrable h0 N (fun x => |deficit lam N x| ^ r))
        (coupled_integrable h0 N b)
      intro ω
      have he : deficit lam N (coupledState lam N ω) =
          f (coupledState lam N ω) + g (coupledState lam N ω) - c := by
        have hp := congrArg (Nat.cast : ℕ → ℝ) (Ex.population lam N ω)
        push_cast at hp
        change (S (coupledState lam N ω) : ℝ) + I (coupledState lam N ω) +
          R (coupledState lam N ω) = (N : ℝ) + 2 at hp
        dsimp [deficit, f, g, c]
        rw [← add_div, ← sub_div]
        congr 1
        linarith
      simp only [Function.comp_apply, he]
      exact abs_sub_rpow_bound (hf _) (hg _) hc hr
    _ = (2 : ℝ) ^ (r - 1) *
        (expect lam N (fun x => f x ^ r) + expect lam N (fun x => g x ^ r)) + c ^ r := by
      rw [coupled_expect h0]
      unfold b expect
      rw [integral_add, integral_const_mul, integral_add]
      · simp
      · exact Chain.final_integrable _
      · exact Chain.final_integrable _
      · exact Chain.final_integrable _
      · exact Chain.final_integrable _
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hBR' (hBS N)) (by positivity))
      (Real.rpow_le_rpow hc hc2 (zero_lt_one.trans_le hr).le)

private theorem first_recovery_mass {lam : ℝ} (h0 : 0 < lam) {N : ℕ} (hN : 1 ≤ N) :
    1 / (1 + lam * N) ≤ ((final lam N).toMeasure).real {(N, 0, 2)} := by
  let y : State := (N, 0, 2)
  have hy : Chain.Absorbing y := Or.inr rfl
  have hstep : step lam (N, 1, 1) y = ENNReal.ofReal (1 / (1 + lam * N)) := by
    unfold step
    rw [dite_eq_left ⟨h0, hN, Nat.zero_lt_succ 0⟩]
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply_fintype]
    simp [y, coin, S, I, R, pInf]
    congr 1
    field_simp
    ring
  have hmono (k : ℕ) :
      stepIter lam k (N, 1, 1) y ≤ stepIter lam (k + 1) (N, 1, 1) y := by
    change _ ≤ ((stepIter lam k (N, 1, 1)).bind (step lam)) y
    rw [PMF.bind_apply]
    have hb := ENNReal.le_tsum (f := fun x => stepIter lam k (N, 1, 1) x * step lam x y) y
    rwa [Chain.step_eq_pure_of_absorbing hy, PMF.pure_apply_self, mul_one] at hb
  have hb : (step lam (N, 1, 1)) y ≤ final lam N y := by
    have hk (k : ℕ) : (step lam (N, 1, 1)) y ≤ stepIter lam (k + 1) (N, 1, 1) y := by
      induction k with
      | zero => simp [stepIter]
      | succ k ih => exact ih.trans (hmono (k + 1))
    have he : 2 * N = (2 * N - 1) + 1 := by omega
    unfold final
    rw [he]
    exact hk _
  rw [hstep] at hb
  change _ ≤ (final lam N).toMeasure.real {y}
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (1 + lam * (N : ℝ)))] using
    ENNReal.toReal_mono (PMF.apply_ne_top _ _) hb

/-- Above criticality, the infected deficit converges in law-level L^p precisely below
both the limiting-law moment threshold and the immediate-recovery threshold. -/
theorem theorem7_iii_lp_proof (lam : ℝ) (h1 : 1 < lam) (p : ℝ) (hp : 1 ≤ p) :
    ConvInLp p (fun N => lawOf lam N fun x => ((N : ℝ) - I x) / (N : ℝ) ^ (1 / lam))
      (expOfPowExpLaw lam) ↔ p < min lam (lam / (lam - 1)) := by
  have h0 := zero_lt_one.trans h1
  have hp0 := zero_lt_one.trans_le hp
  change ConvInLp p (fun N => lawOf lam N (deficit lam N)) _ ↔ _
  rw [lt_min_iff]
  constructor
  · intro hLp
    have hpl : p < lam := lt_of_not_ge fun hle =>
      GammaMoments.not_integrable_expOfPowExpLaw_rpow h0 hle hLp.2.2.1
    refine ⟨hpl, lt_of_not_ge fun hle => ?_⟩
    let a : ℝ := 1 - 1 / lam
    let z : ℕ → ℝ := fun N => (N : ℝ) ^ a
    let m : ℕ → ℝ := fun N => 1 / ((1 + lam) * N)
    have ha : 0 < a := sub_pos.mpr ((div_lt_one h0).2 h1)
    have ha1 : 1 ≤ p * a := le_of_not_gt fun h => hle.not_gt ((threshold_iff h1).mpr h)
    refine not_convInLp_of_atom p _ _ z m (1 / (1 + lam)) hp0
      (theorem4_iii_proof lam h1) hLp.2.2.1 hLp.2.1 ?_ (by positivity) ?_ ?_ hLp
    · intro N
      by_cases hN : N = 0
      · subst N
        simp [m]
      have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
      have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      have hn0 := zero_lt_one.trans_le hn
      have he : deficit lam N (N, 0, 2) = z N := by
        simp only [deficit, I, Nat.cast_zero, sub_zero, Ex.uN, z, a]
        rw [Real.rpow_sub hn0, Real.rpow_one]
      calc
        m N ≤ 1 / (1 + lam * N) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
        _ ≤ (final lam N).toMeasure.real {(N, 0, 2)} := first_recovery_mass h0 hN1
        _ ≤ _ := by
          change _ ≤ ((finalLaw lam N : Measure State).map (deficit lam N)).real {z N}
          have hm : ((finalLaw lam N : Measure State).map (deficit lam N)) {z N} =
              (finalLaw lam N : Measure State) (deficit lam N ⁻¹' {z N}) :=
            Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)
          change _ ≤ (((finalLaw lam N : Measure State).map (deficit lam N)) {z N}).toReal
          rw [hm]
          exact measureReal_mono (Set.singleton_subset_iff.mpr (by simpa only [Set.mem_preimage,
            Set.mem_singleton_iff] using he))
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hn0 := zero_lt_one.trans_le hn
      have hpow : (N : ℝ) ≤ |z N| ^ p := by
        change (N : ℝ) ≤ |(N : ℝ) ^ a| ^ p
        rw [abs_of_nonneg (Real.rpow_nonneg hn0.le _), ← Real.rpow_mul hn0.le]
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hn (show 1 ≤ a * p by simpa [mul_comm] using ha1)
      calc
        1 / (1 + lam) = (N : ℝ) * m N := by
          dsimp [m]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by dsimp [m]; positivity)
    · simpa only [z, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), Function.comp_def] using
        (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  · intro ⟨hpl, hps⟩
    obtain ⟨r, hpr, hr⟩ := exists_between (lt_min hpl hps)
    have hr1 := hp.trans hpr.le
    have hrl := hr.trans_le (min_le_left _ _)
    have hrs := hr.trans_le (min_le_right _ _)
    let Y : ℕ → Cp.Space → ℝ := fun N => deficit lam N ∘ coupledState lam N
    have hZ := T3.hasLaw_ratio lam
    exact convInLp_of_tendsto_ae_of_limit_moment (Y := Y) hp0 hpr
      (fun N => ((measurable_of_countable _).comp (measurable_coupledState lam N)).aemeasurable)
      hZ.aemeasurable (fun N => map_coupledState h0 N _) hZ.map_eq
      (fun N => coupled_integrable h0 N (fun x => |deficit lam N x| ^ r))
      (uniform_deficit_bound h1 hr1 hrl hrs)
      (GammaMoments.integrable_expOfPowExpLaw_rpow h0 (by linarith) hrl)
      (deficit_ae_limit h1)

end ChaseEscape.Thm
