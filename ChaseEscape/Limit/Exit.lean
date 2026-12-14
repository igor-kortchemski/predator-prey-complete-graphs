module

public import ChaseEscape.Limit.Sandwich
import ChaseEscape.Calc.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The terminal recovery count and the two exit regimes on the Kendall space. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace ChaseEscape.Ex

/-- The supercritical normalization. -/
noncomputable def uN (lam : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (1 / lam)

/-- Recovery-clock cutoff at the last infection epoch. -/
noncomputable def cutoff (lam : ℝ) (N : ℕ) (ω : Cp.Space) : ℝ :=
  Cp.X ω * (Cp.H N ω / Cp.B ω) ^ (1 / lam)

/-- Number of recovery arrivals through the last infection epoch, including the initial one. -/
noncomputable def YStar (lam : ℝ) (N : ℕ) (ω : Cp.Space) : ℕ :=
  {j | Cp.G j ω ≤ cutoff lam N ω}.ncard

/-- The recovered population in the coupled final state. -/
noncomputable def recovered (lam : ℝ) (N : ℕ) (ω : Cp.Space) : ℕ :=
  R (mergeFinal lam N (Cp.toClock lam ω))

/-- The infected population in the coupled final state. -/
noncomputable def infected (lam : ℝ) (N : ℕ) (ω : Cp.Space) : ℕ :=
  I (mergeFinal lam N (Cp.toClock lam ω))

private theorem ae_G_strictMono : ∀ᵐ ω ∂Cp.commonMeasure, StrictMono (fun j => Cp.G j ω) := by
  have hp := (measurePreserving_snd (μ := Y3.P) (ν := Y3.P)).quasiMeasurePreserving.ae Y3.ae_pos
  filter_upwards [hp] with ω hω
  apply strictMono_nat_of_lt_succ
  intro j
  change Y3.H j ω.2 < Y3.H (j + 1) ω.2
  rw [Y3.H_succ]
  exact lt_add_of_pos_right _ (hω _)

private theorem finite_sublevel {z : ℕ → ℝ} (hz : Tendsto z atTop atTop) (t : ℝ) :
    {j | z j ≤ t}.Finite := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hz.eventually (eventually_gt_atTop t))
  exact (finite_Iio k).subset fun j hj => lt_of_not_ge fun h => (hk j h).not_ge hj

/-- The unimpeded recovery count agrees almost surely with the Kendall count. -/
theorem ae_rProc_eq_YStar {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ ω ∂Cp.commonMeasure, ∀ N,
      rProc (sigma lam N N (Cp.toClock lam ω)) (Cp.toClock lam ω) = YStar lam N ω := by
  have hg := (Cp.measurePreserving_toClock h0).quasiMeasurePreserving.ae (K1.ae_good lam 0)
  filter_upwards [Cp.ae_HG_pos, Cp.ae_sigma_toClock h0, Cp.ae_rho_toClock lam, hg]
    with ω hp hs hr hg N
  let c := Cp.toClock lam ω
  let t := sigma lam N N c
  have hB : 0 < Cp.B ω := by simpa using hp.1 0
  have hX : 0 < Cp.X ω := by simpa using hp.2 0
  have hExp : Real.exp t = (Cp.H N ω / Cp.B ω) ^ (1 / lam) := by
    change Real.exp (sigma lam N N c) = _
    rw [hs, Cp.sigmaStar, Nat.sub_self, Cp.H_zero,
      Real.rpow_def_of_pos (div_pos (hp.1 N) hB), one_div, mul_comm]
  have hset : {j | rho j c ≤ t} = {j | Cp.G j ω ≤ cutoff lam N ω} := by
    ext j
    change _ ≤ _ ↔ _ ≤ _
    rw [← Real.exp_le_exp, hr, Cp.rhoStar, Real.exp_log (div_pos (hp.2 j) hX),
      div_le_iff₀ hX, hExp, cutoff, mul_comm]
  have hzero : rho 0 c ≤ t := by
    rw [K1.rho_zero]
    exact Finset.sum_nonneg fun j _ => div_nonneg (hg.death_pos j).le (by positivity)
  have he : {j | rho j c ≤ t} = insert 0 {j : ℕ | 1 ≤ j ∧ rho j c ≤ t} := by
    ext j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hzero]
    · simp [hj.ne', Nat.succ_le_of_lt hj]
  have hf : {j : ℕ | 1 ≤ j ∧ rho j c ≤ t}.Finite :=
    (finite_sublevel hg.birth_tendsto t).subset fun _ hj => hj.2
  change 1 + {j : ℕ | 1 ≤ j ∧ rho j c ≤ t}.ncard = _
  rw [YStar, ← hset, he, ncard_insert_of_notMem (by simp) hf, Nat.add_comm]

/-- The normalized terminal recovery count converges almost surely to the exponential ratio. -/
theorem ae_YStar_limit {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ ω ∂Cp.commonMeasure,
      Tendsto (fun N => (YStar lam N ω : ℝ) / uN lam N) atTop
        (𝓝 (Cp.X ω / Cp.B ω ^ (1 / lam))) := by
  filter_upwards [Cp.ae_HG_pos, Cp.ae_HG_div, ae_G_strictMono] with ω hp hd hm
  have hB : 0 < Cp.B ω := by simpa using hp.1 0
  have hX : 0 < Cp.X ω := by simpa using hp.2 0
  have hpos : 0 < Cp.X ω / Cp.B ω ^ (1 / lam) := by positivity
  have hu : Tendsto (uN lam) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr h0)).comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun N => cutoff lam N ω / uN lam N) atTop
      (𝓝 (Cp.X ω / Cp.B ω ^ (1 / lam))) := by
    have h := (hd.1.rpow_const (p := 1 / lam) (Or.inl one_ne_zero)).mul_const
      (Cp.X ω / Cp.B ω ^ (1 / lam))
    rw [Real.one_rpow, one_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [cutoff, uN, Real.div_rpow (hp.1 N).le hn.le,
      Real.div_rpow (hp.1 N).le hB.le]
    ring
  have hc : Tendsto (fun N => cutoff lam N ω) atTop atTop :=
    (hratio.pos_mul_atTop hpos hu).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      have hn : 0 < uN lam N := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
      exact div_mul_cancel₀ _ hn.ne')
  have h := (Inversion.tendsto_ncard_le_div hm hd.2 hc).mul hratio
  rw [one_mul] at h
  apply h.congr
  intro N
  have hcut : 0 < cutoff lam N ω :=
    mul_pos hX (Real.rpow_pos_of_pos (div_pos (hp.1 N) hB) _)
  exact div_mul_div_cancel₀ hcut.ne'

/-- Conservation of the total population holds at every coupled final state. -/
theorem population (lam : ℝ) (N : ℕ) (ω : Cp.Space) :
    Dn.survivor lam N ω + infected lam N ω + recovered lam N ω = N + 2 := by
  change S (mergePath lam N (2 * N) _) + I (mergePath lam N (2 * N) _) +
    R (mergePath lam N (2 * N) _) = _
  rw [← K2.augmentedPath_state]
  obtain ⟨hj, hk, _, hx, _⟩ := K2.augmentedPath_invariant lam N (2 * N) (Cp.toClock lam ω)
  rw [hx]
  simp only [S, I, R]
  omega

/-- With susceptible vertices remaining, the final infected population is zero. -/
theorem infected_eq_zero {lam : ℝ} {N : ℕ} {ω : Cp.Space}
    (h : Dn.survivor lam N ω ≠ 0) : infected lam N ω = 0 := by
  have ha := K2.absorbed_at_index lam N (Cp.toClock lam ω)
  have he := K2.mergePath_eq_min lam N (2 * N) (Cp.toClock lam ω)
  have hle : K2.absorptionIndex lam N (Cp.toClock lam ω) ≤ 2 * N :=
    K2.absorptionIndex_le (K2.absorbed_by lam N (Cp.toClock lam ω)) |>.trans (Nat.sub_le _ _)
  rw [min_eq_right hle] at he
  rw [← he] at ha
  exact ha.resolve_left h

/-- Below criticality the coupled process eventually leaves susceptible vertices. -/
theorem ae_exit_subcritical {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∀ᵐ ω ∂Cp.commonMeasure, ∀ᶠ N in atTop, Dn.survivor lam N ω ≠ 0 := by
  filter_upwards [Dn.ae_survivor_subcritical h0 h1, Cp.ae_HG_pos] with ω ht hp
  have hx : 0 < Cp.X ω := by simpa using hp.2 0
  filter_upwards [ht.eventually (Ioi_mem_nhds (Real.rpow_pos_of_pos hx lam))] with N hN
  intro hz
  simp [hz] at hN

private theorem ae_criticalCount_zero :
    ∀ᵐ ω ∂Cp.commonMeasure, (Dn.criticalCount ω = 0 ↔ Cp.X ω ≤ Cp.B ω) := by
  have hp := (measurePreserving_fst (μ := Y3.P) (ν := Y3.P)).quasiMeasurePreserving.ae Y3.ae_pos
  filter_upwards [hp, Cp.ae_HG_div] with ω hp hd
  have hm : Monotone (fun j => Cp.H j ω) := monotone_nat_of_le_succ fun j => by
    change Y3.H j ω.1 ≤ Y3.H (j + 1) ω.1
    rw [Y3.H_succ]
    exact le_add_of_nonneg_right (hp _).le
  have hH : Tendsto (fun j => Cp.H j ω) atTop atTop := by
    apply (hd.1.pos_mul_atTop zero_lt_one tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
    exact div_mul_cancel₀ _ (by exact_mod_cast hj.ne')
  have hf : {j | Cp.H j ω < Cp.X ω}.Finite :=
    (finite_sublevel hH (Cp.X ω)).subset fun j hj =>
      show Cp.H j ω ≤ Cp.X ω from (show Cp.H j ω < Cp.X ω from hj).le
  rw [Dn.criticalCount, ncard_eq_zero hf]
  constructor
  · intro he
    by_contra! h
    have hz : 0 ∈ {j | Cp.H j ω < Cp.X ω} := by simpa using h
    rw [he] at hz
    exact hz
  · intro hx
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact (not_lt_of_ge (hx.trans (by simpa using hm (Nat.zero_le j)))) hj

/-- At criticality the eventual exit event is determined by the two initial exponentials. -/
theorem ae_exit_critical :
    ∀ᵐ ω ∂Cp.commonMeasure, ∀ᶠ N in atTop,
      (Dn.survivor 1 N ω = 0 ↔ Cp.X ω ≤ Cp.B ω) := by
  filter_upwards [Dn.ae_survivor_critical, ae_criticalCount_zero] with ω hs hc
  exact hs.mono fun N h => h ▸ hc

/-- Above criticality the coupled process eventually infects all susceptible vertices. -/
theorem ae_exit_supercritical {lam : ℝ} (h1 : 1 < lam) :
    ∀ᵐ ω ∂Cp.commonMeasure, ∀ᶠ N in atTop, Dn.survivor lam N ω = 0 :=
  Dn.ae_survivor_supercritical h1

/-- At full infection the recovered population is the unimpeded recovery count. -/
theorem ae_recovered_eq_YStar {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ ω ∂Cp.commonMeasure, ∀ᶠ N in atTop,
      Dn.survivor lam N ω = 0 → recovered lam N ω = YStar lam N ω := by
  have hp : ∀ᵐ ω ∂Cp.commonMeasure, ∀ n : ℕ,
      Dn.survivor lam (n + 1) ω = 0 →
      recovered lam (n + 1) ω =
        rProc (sigma lam (n + 1) (n + 1) (Cp.toClock lam ω)) (Cp.toClock lam ω) :=
    ae_all_iff.mpr fun n => (Cp.measurePreserving_toClock h0).quasiMeasurePreserving.ae
      ((Clocks.proposition1_2_ii_proof lam h0 (n + 1) (Nat.succ_pos n)).mono fun _ h hS => (h hS).2.2)
  filter_upwards [hp, ae_rProc_eq_YStar h0] with ω hp hr
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN hS
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact (hp n hS).trans (hr (n + 1))

/-- At criticality the recovered proportion tends to the truncated exponential ratio. -/
theorem ae_recovered_critical :
    ∀ᵐ ω ∂Cp.commonMeasure,
      Tendsto (fun N => (recovered 1 N ω : ℝ) / N) atTop (𝓝 (min 1 (Cp.X ω / Cp.B ω))) := by
  filter_upwards [ae_exit_critical, ae_recovered_eq_YStar one_pos, ae_YStar_limit one_pos,
    Dn.ae_survivor_critical, Cp.ae_HG_pos] with ω he hr hy hs hp
  have hb : 0 < Cp.B ω := by simpa using hp.1 0
  by_cases hx : Cp.X ω ≤ Cp.B ω
  · rw [min_eq_right ((div_le_one hb).mpr hx)]
    simp only [uN, div_one, Real.rpow_one] at hy
    refine hy.congr' ?_
    filter_upwards [he, hr] with N he hr
    rw [hr (he.mpr hx)]
  · rw [min_eq_left ((one_le_div hb).mpr (le_of_not_ge hx))]
    have hsmall : Tendsto (fun N : ℕ => (2 - (Dn.criticalCount ω : ℝ)) / (N : ℝ))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          (2 - (Dn.criticalCount ω : ℝ))
    have ht := hsmall.const_add 1
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards [he, hs, eventually_gt_atTop (0 : ℕ)] with N he hs hN
    have hI := infected_eq_zero (hx ∘ he.mp)
    have hpop := population 1 N ω
    rw [hI, hs, add_zero] at hpop
    have hR : (recovered 1 N ω : ℝ) = N + 2 - Dn.criticalCount ω := by
      have h := congrArg (Nat.cast : ℕ → ℝ) hpop
      push_cast at h
      linarith
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [hR]
    field_simp
    ring

/-- At criticality the susceptible proportion tends to zero. -/
theorem ae_survivor_fraction_critical :
    ∀ᵐ ω ∂Cp.commonMeasure,
      Tendsto (fun N => (Dn.survivor 1 N ω : ℝ) / N) atTop (𝓝 0) := by
  filter_upwards [Dn.ae_survivor_critical] with ω hs
  have ht := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
    (Dn.criticalCount ω : ℝ)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [hs] with N hs
  simp only [Function.comp_apply, hs, div_eq_mul_inv]

end ChaseEscape.Ex
