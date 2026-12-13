import Migration.ScalarChain

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace AngularPiece


variable (p : AngularPiece) (d : Datum)

/-- Excess above the desired moving upper bound for the center.
The derivative factors into a positive radius times an angular expression. -/
def gap (B : ℝ → ℝ) (s : ℝ) := (p.center d s).im + 7/1000 - p.radius d s * B s

def comparison (B : ℝ → ℝ) (s : ℝ) :=
  (centerRate (p.f s)).im + logRate (p.f s)*B s + deriv B s

theorem gap_deriv {B : ℝ → ℝ} {s : ℝ} (h : DifferentiableAt ℝ B s) :
    HasDerivAt (p.gap d B) (-(p.radius d s) * p.comparison B s) s := by
  have dc := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (p.dcenter d s)
  apply ((dc.add_const (7/1000)).sub ((p.dradius d s).mul h.hasDerivAt)).congr_deriv
  simp only [Complex.imCLM_apply,Complex.neg_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,comparison]
  ring

theorem gap_mono {B : ℝ → ℝ} (db : Differentiable ℝ B)
    (test : ∀ s ∈ Ioo 0 p.S, p.comparison B s ≤ 0) :
    MonotoneOn (p.gap d B) (Icc 0 p.S) := by
  have a : Differentiable ℝ (p.gap d B) :=
    fun s => (p.gap_deriv d (db s)).differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) a.continuous.continuousOn a.differentiableOn
  intro s hs
  rw [interior_Icc] at hs
  rw [(p.gap_deriv d (db s)).deriv]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (p.radius_pos d s).le) (test s hs)

variable (F : ℕ → AngularPiece) (n : ℕ)

/-- On each panel only a differential inequality involving its own
angle is tested. The positive integrating factor is never estimated. -/
structure Barrier (B : ℕ → ℝ → ℝ) : Prop where
  smooth : ∀ i ≤ n, Differentiable ℝ (B i)
  start : 29/1000 ≤ B n (F n).S
  seam : ∀ i < n, B (i+1) 0 ≤ B i (F i).S
  test : ∀ i ≤ n, ∀ s ∈ Ioo 0 (F i).S, (F i).comparison (B i) s ≤ 0
  target : B 0 0 ≤ -(88598/1000000)

variable {F n} {B : ℕ → ℝ → ℝ}

theorem Barrier.nonpos (h : Barrier F n B) {i : ℕ} (hi : i ≤ n) :
    (F i).gap (right F n i) (B i) 0 ≤ 0 := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have a := (F n).gap_mono (right F n n) (h.smooth n le_rfl) (h.test n le_rfl)
      (show (0:ℝ) ∈ Icc 0 (F n).S from ⟨le_rfl,(F n).size.le⟩)
      ⟨(F n).size.le,le_rfl⟩ (F n).size.le
    apply a.trans
    rw [gap,mean_end,radius_end,right_end]
    norm_num [seed]
    linarith only [h.start]
  | of_succ i hi ih =>
    have a := (F i).gap_mono (right F n i) (h.smooth i (by omega)) (h.test i (by omega))
      (show (0:ℝ) ∈ Icc 0 (F i).S from ⟨le_rfl,(F i).size.le⟩)
      ⟨(F i).size.le,le_rfl⟩ (F i).size.le
    apply a.trans
    rw [gap,center_end,radius_end,right_step F n hi]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (h.seam i hi)
      ((F (i+1)).radius_pos (right F n (i+1)) 0).le) _).trans ih

theorem Barrier.height (h : Barrier F n B) :
    ((F 0).center (right F n 0) 0).im +
      (F 0).radius (right F n 0) 0 * (88598/1000000) ≤ -(7/1000) := by
  have v := h.nonpos (Nat.zero_le n)
  unfold gap at v
  have a := mul_le_mul_of_nonneg_left h.target ((F 0).radius_pos (right F n 0) 0).le
  linarith only [v,a]

end AngularPiece


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.gap_deriv
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.gap_mono
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Barrier.nonpos
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Barrier.height
