module

public import ChaseEscape.Defs
public import Mathlib

/-! # Negative criteria for convergence of laws in `L^p`

This file proves law-level obstructions to `ConvInLp` using moments, truncation, and escaping
atoms.  The arguments do not require a coupling of the laws on a common probability space.
-/

public section

namespace ChaseEscape

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

/-- A finite limiting moment and an eventual uniform strict lower bound on the moments rule out
`ConvInLp`. -/
theorem not_convInLp_of_liminf_gt (p : ℝ) (μs : ℕ → ProbabilityMeasure ℝ)
    (μ : ProbabilityMeasure ℝ) (_hdist : ConvInDist μs μ)
    (_hμ : Integrable (fun x : ℝ => |x| ^ p) (μ : Measure ℝ)) (c : ℝ)
    (hc : (∫ x, |x| ^ p ∂(μ : Measure ℝ)) < c)
    (hlim : ∀ᶠ N in atTop, c ≤ ∫ x, |x| ^ p ∂(μs N : Measure ℝ)) :
    ¬ ConvInLp p μs μ := by
  intro hLp
  have hlt := hLp.2.2.2.eventually (gt_mem_nhds hc)
  obtain ⟨N, hNlt, hNge⟩ := (hlt.and hlim).exists
  exact (not_lt_of_ge hNge) hNlt

private noncomputable def momentTrunc (p M : ℝ) (hp : 0 ≤ p) (hM : 0 ≤ M) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ => min (|x| ^ p) M)
    ((continuous_abs.rpow_const fun _ => Or.inr hp).min continuous_const) M
    (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.rpow_nonneg (abs_nonneg x) p) hM)]
      exact min_le_right _ _)

/-- For every nonnegative truncation level, the truncated `p`-th moments converge under weak
convergence of laws. -/
theorem tendsto_integral_min_abs_rpow (p : ℝ) (μs : ℕ → ProbabilityMeasure ℝ)
    (μ : ProbabilityMeasure ℝ) (hp : 0 < p) (hdist : ConvInDist μs μ) (M : ℝ) (hM : 0 ≤ M) :
    Tendsto (fun N => ∫ x, min (|x| ^ p) M ∂(μs N : Measure ℝ)) atTop
      (𝓝 (∫ x, min (|x| ^ p) M ∂(μ : Measure ℝ))) := by
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hdist
    (momentTrunc p M hp.le hM)

private lemma tendsto_integral_min_natCast (p : ℝ) (μ : ProbabilityMeasure ℝ) (hp : 0 < p)
    (hμ : Integrable (fun x : ℝ => |x| ^ p) (μ : Measure ℝ)) :
    Tendsto (fun M : ℕ => ∫ x, min (|x| ^ p) (M : ℝ) ∂(μ : Measure ℝ)) atTop
      (𝓝 (∫ x, |x| ^ p ∂(μ : Measure ℝ))) := by
  apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun x : ℝ => |x| ^ p)
  · intro M
    exact ((continuous_abs.rpow_const fun _ => Or.inr hp.le).min continuous_const).aestronglyMeasurable
  · exact hμ
  · intro M
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (le_min (Real.rpow_nonneg (abs_nonneg x) p) (Nat.cast_nonneg M))]
      exact min_le_left _ _
  · exact Eventually.of_forall fun x => by
      refine tendsto_const_nhds.congr' ?_
      exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (|x| ^ p))).mono
        fun M hM => by simp [min_eq_left hM]

/-- **Fatou's inequality for weakly converging laws.**  If all the approximating laws have finite
`p`-th moments and their real integrals are bounded above, the limiting integral is at most their
real-valued `liminf`. -/
theorem integral_abs_rpow_le_liminf (p : ℝ) (μs : ℕ → ProbabilityMeasure ℝ)
    (μ : ProbabilityMeasure ℝ) (hp : 0 < p) (hdist : ConvInDist μs μ)
    (hμs : ∀ N, Integrable (fun x : ℝ => |x| ^ p) (μs N : Measure ℝ))
    (hbdd : atTop.IsBoundedUnder (· ≤ ·)
      (fun N => ∫ x, |x| ^ p ∂(μs N : Measure ℝ))) :
    (∫ x, |x| ^ p ∂(μ : Measure ℝ)) ≤
      liminf (fun N => ∫ x, |x| ^ p ∂(μs N : Measure ℝ)) atTop := by
  have hnonneg : ∀ N, 0 ≤ ∫ x, |x| ^ p ∂(μs N : Measure ℝ) := fun N =>
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg x) p
  have htrunc_nonneg (M : ℕ) (N : ℕ) :
      0 ≤ ∫ x, min (|x| ^ p) (M : ℝ) ∂(μs N : Measure ℝ) :=
    integral_nonneg fun x => le_min (Real.rpow_nonneg (abs_nonneg x) p) (Nat.cast_nonneg M)
  have htrunc_bdd (M : ℕ) : atTop.IsBoundedUnder (· ≥ ·)
      (fun N => ∫ x, min (|x| ^ p) (M : ℝ) ∂(μs N : Measure ℝ)) :=
    ⟨0, by simpa only [eventually_map] using Eventually.of_forall (htrunc_nonneg M)⟩
  have htrunc_le (M : ℕ) :
      (∫ x, min (|x| ^ p) (M : ℝ) ∂(μ : Measure ℝ)) ≤
        liminf (fun N => ∫ x, |x| ^ p ∂(μs N : Measure ℝ)) atTop := by
    have ht := tendsto_integral_min_abs_rpow p μs μ hp hdist (M : ℝ) (Nat.cast_nonneg M)
    have hle :
        liminf (fun N => ∫ x, min (|x| ^ p) (M : ℝ) ∂(μs N : Measure ℝ)) atTop ≤
          liminf (fun N => ∫ x, |x| ^ p ∂(μs N : Measure ℝ)) atTop := by
      apply liminf_le_liminf
      · exact Eventually.of_forall fun N => integral_mono_of_nonneg
          (Eventually.of_forall fun x =>
            le_min (Real.rpow_nonneg (abs_nonneg x) p) (Nat.cast_nonneg M))
          (hμs N) (Eventually.of_forall fun x => min_le_left _ _)
      · exact htrunc_bdd M
      · exact hbdd.isCoboundedUnder_ge
    calc
      (∫ x, min (|x| ^ p) (M : ℝ) ∂(μ : Measure ℝ)) =
          liminf (fun N => ∫ x, min (|x| ^ p) (M : ℝ) ∂(μs N : Measure ℝ)) atTop :=
        ht.liminf_eq.symm
      _ ≤ liminf (fun N => ∫ x, |x| ^ p ∂(μs N : Measure ℝ)) atTop := hle
  by_cases hμ : Integrable (fun x : ℝ => |x| ^ p) (μ : Measure ℝ)
  · exact le_of_tendsto (tendsto_integral_min_natCast p μ hp hμ)
      (Eventually.of_forall htrunc_le)
  · rw [integral_undef hμ]
    exact le_liminf_of_le hbdd.isCoboundedUnder_ge (Eventually.of_forall hnonneg)

/-- **Fatou's inequality in `EReal`.**  Unlike the raw real-valued `liminf`, this formulation
remains meaningful when the real moments are not bounded above. -/
theorem integral_abs_rpow_le_liminf_ereal (p : ℝ) (μs : ℕ → ProbabilityMeasure ℝ)
    (μ : ProbabilityMeasure ℝ) (hp : 0 < p) (hdist : ConvInDist μs μ)
    (hμs : ∀ N, Integrable (fun x : ℝ => |x| ^ p) (μs N : Measure ℝ)) :
    (↑(∫ x, |x| ^ p ∂(μ : Measure ℝ)) : EReal) ≤
      liminf (fun N => (↑(∫ x, |x| ^ p ∂(μs N : Measure ℝ)) : EReal)) atTop := by
  have htrunc_le (M : ℕ) :
      (↑(∫ x, min (|x| ^ p) (M : ℝ) ∂(μ : Measure ℝ)) : EReal) ≤
        liminf (fun N => (↑(∫ x, |x| ^ p ∂(μs N : Measure ℝ)) : EReal)) atTop := by
    have ht : Tendsto
        (fun N => (↑(∫ x, min (|x| ^ p) (M : ℝ) ∂(μs N : Measure ℝ)) : EReal)) atTop
        (𝓝 (↑(∫ x, min (|x| ^ p) (M : ℝ) ∂(μ : Measure ℝ)) : EReal)) :=
      EReal.tendsto_coe.2 (tendsto_integral_min_abs_rpow p μs μ hp hdist (M : ℝ)
        (Nat.cast_nonneg M))
    calc
      (↑(∫ x, min (|x| ^ p) (M : ℝ) ∂(μ : Measure ℝ)) : EReal) =
          liminf (fun N =>
            (↑(∫ x, min (|x| ^ p) (M : ℝ) ∂(μs N : Measure ℝ)) : EReal)) atTop :=
        ht.liminf_eq.symm
      _ ≤ liminf (fun N => (↑(∫ x, |x| ^ p ∂(μs N : Measure ℝ)) : EReal)) atTop :=
        liminf_le_liminf
          (Eventually.of_forall fun N => EReal.coe_le_coe (integral_mono_of_nonneg
            (Eventually.of_forall fun x =>
              le_min (Real.rpow_nonneg (abs_nonneg x) p) (Nat.cast_nonneg M))
            (hμs N) (Eventually.of_forall fun x => min_le_left _ _)))
          isBounded_ge_of_bot isCobounded_ge_of_top
  by_cases hμ : Integrable (fun x : ℝ => |x| ^ p) (μ : Measure ℝ)
  · exact le_of_tendsto (EReal.tendsto_coe.2 (tendsto_integral_min_natCast p μ hp hμ))
      (Eventually.of_forall htrunc_le)
  · rw [integral_undef hμ, EReal.coe_zero]
    exact le_liminf_of_le isCobounded_ge_of_top (Eventually.of_forall fun N =>
      EReal.coe_le_coe (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg x) p))

private lemma moment_trunc_add_atom_le (p M m x : ℝ) (hp : 0 < p) (hM : 0 ≤ M)
    (μ : ProbabilityMeasure ℝ) (hint : Integrable (fun y : ℝ => |y| ^ p) (μ : Measure ℝ))
    (hxM : M ≤ |x| ^ p) (hmass : m ≤ (μ : Measure ℝ).real {x}) :
    (∫ y, min (|y| ^ p) M ∂(μ : Measure ℝ)) + (|x| ^ p - M) * m ≤
      ∫ y, |y| ^ p ∂(μ : Measure ℝ) := by
  have htrunc : Integrable (fun y : ℝ => min (|y| ^ p) M) (μ : Measure ℝ) :=
    (momentTrunc p M hp.le hM).integrable (μ : Measure ℝ)
  have hex : Integrable (fun y : ℝ => |y| ^ p - min (|y| ^ p) M) (μ : Measure ℝ) :=
    hint.sub htrunc
  calc
    (∫ y, min (|y| ^ p) M ∂(μ : Measure ℝ)) + (|x| ^ p - M) * m ≤
        (∫ y, min (|y| ^ p) M ∂(μ : Measure ℝ)) +
          (|x| ^ p - M) * (μ : Measure ℝ).real {x} :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hxM))
    _ = (∫ y, min (|y| ^ p) M ∂(μ : Measure ℝ)) +
          ∫ y in {x}, (|y| ^ p - min (|y| ^ p) M) ∂(μ : Measure ℝ) := by
      rw [integral_singleton, min_eq_right hxM]
      simp only [smul_eq_mul]
      ring
    _ ≤ (∫ y, min (|y| ^ p) M ∂(μ : Measure ℝ)) +
          ∫ y, (|y| ^ p - min (|y| ^ p) M) ∂(μ : Measure ℝ) := by
      apply add_le_add le_rfl
      exact integral_mono_measure (μ : Measure ℝ).restrict_le_self
        (Eventually.of_forall fun y => sub_nonneg.mpr (min_le_left _ _)) hex
    _ = ∫ y, |y| ^ p ∂(μ : Measure ℝ) := by
      rw [integral_sub hint htrunc]
      ring

/-- Escaping atoms carrying a uniformly positive amount of `p`-th moment prevent `ConvInLp`. -/
theorem not_convInLp_of_atom (p : ℝ) (μs : ℕ → ProbabilityMeasure ℝ)
    (μ : ProbabilityMeasure ℝ) (x m : ℕ → ℝ) (κ : ℝ) (hp : 0 < p)
    (hdist : ConvInDist μs μ)
    (hμ : Integrable (fun y : ℝ => |y| ^ p) (μ : Measure ℝ))
    (hμs : ∀ N, Integrable (fun y : ℝ => |y| ^ p) (μs N : Measure ℝ))
    (hmass : ∀ N, m N ≤ (μs N : Measure ℝ).real {x N}) (hκ : 0 < κ)
    (hκmom : ∀ᶠ N in atTop, κ ≤ |x N| ^ p * m N)
    (hx : Tendsto (fun N => |x N|) atTop atTop) : ¬ ConvInLp p μs μ := by
  have hxp : Tendsto (fun N => |x N| ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp).comp hx
  obtain ⟨M : ℕ, hM⟩ :=
    ((tendsto_integral_min_natCast p μ hp hμ).eventually
      (lt_mem_nhds (show (∫ y, |y| ^ p ∂(μ : Measure ℝ)) - κ / 8 <
        ∫ y, |y| ^ p ∂(μ : Measure ℝ) by linarith))).exists
  have htrunc := tendsto_integral_min_abs_rpow p μs μ hp hdist (M : ℝ) (Nat.cast_nonneg M)
  have htrunc_event := htrunc.eventually
    (lt_mem_nhds (show (∫ y, min (|y| ^ p) (M : ℝ) ∂(μ : Measure ℝ)) - κ / 8 <
      ∫ y, min (|y| ^ p) (M : ℝ) ∂(μ : Measure ℝ) by linarith))
  have hxp_event := hxp.eventually (eventually_ge_atTop (2 * (M : ℝ)))
  intro hLp
  have hmoment_event := hLp.2.2.2.eventually
    (gt_mem_nhds (show (∫ y, |y| ^ p ∂(μ : Measure ℝ)) <
      (∫ y, |y| ^ p ∂(μ : Measure ℝ)) + κ / 8 by linarith))
  obtain ⟨N, hmoment, hκN, htr, hCN⟩ :=
    (hmoment_event.and (hκmom.and (htrunc_event.and hxp_event))).exists
  have hprod : 0 < |x N| ^ p * m N := hκ.trans_le hκN
  have hc : 0 ≤ |x N| ^ p := Real.rpow_nonneg (abs_nonneg (x N)) p
  have hm : 0 ≤ m N := by nlinarith
  have hex : κ / 2 ≤ (|x N| ^ p - (M : ℝ)) * m N := by
    calc
      κ / 2 ≤ (|x N| ^ p * m N) / 2 := by gcongr
      _ = (|x N| ^ p / 2) * m N := by ring
      _ ≤ (|x N| ^ p - (M : ℝ)) * m N := by
        gcongr
        linarith
  have hlower := moment_trunc_add_atom_le p (M : ℝ) (m N) (x N) hp (Nat.cast_nonneg M)
    (μs N) (hμs N) (by linarith) (hmass N)
  linarith only [hM, htr, hex, hlower, hmoment, hκ]

/-- A sequence of finite moments converging to a value strictly above the limiting law's moment is
incompatible with `ConvInLp`. -/
theorem not_convInLp_of_moment_tendsto_gt (p : ℝ) (μs : ℕ → ProbabilityMeasure ℝ)
    (μ : ProbabilityMeasure ℝ) (_hdist : ConvInDist μs μ)
    (_hμ : Integrable (fun x : ℝ => |x| ^ p) (μ : Measure ℝ)) (L : ℝ)
    (hmom : Tendsto (fun N => ∫ x, |x| ^ p ∂(μs N : Measure ℝ)) atTop (𝓝 L))
    (hL : (∫ x, |x| ^ p ∂(μ : Measure ℝ)) < L) : ¬ ConvInLp p μs μ := by
  intro hLp
  have heq := tendsto_nhds_unique hLp.2.2.2 hmom
  linarith

end ChaseEscape
