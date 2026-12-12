import PenalizedMigration.EnergyEvolution

/-! Persistence of a strict half-plane condition in angular coordinates.
There is no hypothesis of continuity in the penalty parameter. -/
noncomputable section
open Set Real MeasureTheory
namespace PenalizedMigration.AngleEnergy


theorem Slice.continuous_height (X : Slice) : Continuous X.height := by
  have hc : Continuous (fun x => X.L * sin (X.q x)) :=
    continuous_const.mul (continuous_sin.comp X.cq)
  exact continuous_const.add ((continuous_prim hc).sub continuous_const)

def Above (X : Slice) := ∀ x ∈ Icc (0:ℝ) 1, 0 < X.height x
def Below (X : Slice) := ∀ x ∈ Icc (0:ℝ) 1, X.height x < 0

namespace Path

variable {X Y : Path} {T : ℝ}

/-- The required bounded set depends only on the reference trajectory. -/
theorem reference_bound (hy : Y.Evolves T) (hf : (Y.atTime 0).μ = 0) :
    ∃ R : ℝ, ∀ t ∈ Icc (0:ℝ) T, Reference R (Y.atTime t) := by
  have hc : Continuous (fun t => (Y.atTime t).L) :=
    continuous_iff_continuousAt.mpr fun t => (Y.dl t).continuousAt
  have hi := isCompact_Icc (a := (0:ℝ)) (b := T)
  obtain ⟨B,hB⟩ := hi.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨D,hD⟩ := (hi.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
    Y.cv.continuousOn
  let A := |(Y.atTime 0).q 1 - (Y.atTime 0).q 0|
  have ha : 0 ≤ A := abs_nonneg _
  refine ⟨|B| + |D| + A,?_⟩
  intro t ht
  have hv : ∀ x ∈ Icc (0:ℝ) 1, |(Y.atTime t).v x| ≤ |D| := by
    intro x hx
    have hw := hD (t,x) ⟨ht,hx⟩
    rw [Real.norm_eq_abs] at hw
    exact hw.trans (le_abs_self _)
  refine ⟨by positivity,(Y.fixed t).trans hf,?_,?_,fun x hx => (hv x hx).trans (by
    linarith [abs_nonneg B])⟩
  · have hl := hB t ht
    rw [Real.norm_eq_abs] at hl
    exact hl.trans ((le_abs_self B).trans (by linarith [abs_nonneg D]))
  · intro x hx
    have hm : |av (Y.atTime t).u| = A := by
      rw [av,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => (Y.atTime t).dq z)
        ((Y.atTime t).cu.intervalIntegrable ..),hy.jump ht]
    have hp := deviation (Y.atTime t).cu (Y.atTime t).cv (Y.atTime t).du hx
    have hq := hp.trans ((av_mono (Y.atTime t).cv.abs continuous_const hv).trans_eq (av_const _))
    linarith only [abs_sub_abs_le_abs_sub ((Y.atTime t).u x) (av (Y.atTime t).u),
      hm,hq,abs_nonneg B]

theorem Launch.same_height (h : Launch X Y) :
    (X.atTime 0).height = (Y.atTime 0).height := by
  funext x
  unfold Slice.height
  rw [h.phase,h.len,h.center]

/-- The statement quantifies over every comparison trajectory after the
threshold has been chosen. In particular it needs no uniform bounds on a family. -/
theorem persistence (hy : Y.Evolves T) (ht : 0 < T) (hf : (Y.atTime 0).μ = 0)
    (early : Above (Y.atTime 0)) (late : Below (Y.atTime T)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : Path, X.Evolves T → Launch X Y →
      |(X.atTime 0).μ| ≤ δ → Above (X.atTime 0) ∧ Below (X.atTime T) := by
  obtain ⟨R,hR⟩ := reference_bound hy hf
  obtain ⟨z,hz,hmax⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) (Y.atTime T).continuous_height.continuousOn
  let g := -(Y.atTime T).height z
  have hg : 0 < g := neg_pos.mpr (late z hz)
  let A := Near.heightK R
  let s := min (1:ℝ) (g / (|A|+1))
  have hs : 0 < s := lt_min zero_lt_one (by positivity)
  have hs' : s ≤ 1 := min_le_left _ _
  have small : A*s < g := by
    have hi : s ≤ g / (|A|+1) := min_le_right _ _
    have hj := (le_div_iff₀ (by positivity : 0 < |A|+1)).mp hi
    linarith only [hj,hs,mul_le_mul_of_nonneg_right (le_abs_self A) hs.le]
  have hb : 0 < barrier R T s 0 := by unfold barrier; positivity
  refine ⟨√(barrier R T s 0),Real.sqrt_pos.mpr hb,?_⟩
  intro X hx h hμ
  have init : X.err Y 0 ≤ barrier R T s 0 := by
    rw [h.cost hf]
    have hi := pow_le_pow_left₀ (abs_nonneg _) hμ 2
    rwa [sq_abs,Real.sq_sqrt hb.le] at hi
  have H := h.comparison hx hy hR
  have hT : T ∈ Icc (0:ℝ) T := ⟨ht.le,le_rfl⟩
  have near : Near R s (X.atTime T) (Y.atTime T) :=
    ⟨hR T hT,hs',hs.le,compare H hs hs' init hT,H.sameTurn T hT⟩
  refine ⟨by unfold Above; rw [h.same_height]; exact early,?_⟩
  intro x hx'
  have hi := (le_abs_self _).trans (near.height_error hx')
  have hj : (Y.atTime T).height x ≤ -g := by
    rw [show -g = (Y.atTime T).height z from neg_neg _]
    exact hmax hx'
  change (X.atTime T).height x - (Y.atTime T).height x ≤ A*s at hi
  linarith only [small,hi,hj]

end Path

end PenalizedMigration.AngleEnergy
