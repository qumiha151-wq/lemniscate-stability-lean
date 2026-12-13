import Migration.LabelTime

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


namespace Panel
open Evolution

def rate (k : ℝ) := 2 * (1005/1000) * k^4

/-- The matrix comparison is evaluated only at positive physical times,
with the original backwards reference coordinate. -/
def SliceTest (P : Panel) (X : ℝ → ℝ → ℂ) (T k b : ℝ) : Prop :=
  ∀ s ∈ Ioo 0 b, Controls (X (T-P.t s)) (rate k / P.ρ s ^ 4)

variable (P : Panel)

theorem advance (cl : P.Clock) {X : ℝ → ℝ → ℂ} {T k b e : ℝ}
    (hb : b ∈ Ioc 0 P.S) (ht : P.t b ≤ T)
    (old : Windows X (T-P.t b) e) (slice : P.SliceTest X T k b) :
    Windows X (T-P.t 0) (e + 2*((1005/1000)*P.S*k^4)) := by
  obtain ⟨c,cc,cz,cb,d⟩ := P.inverse_time cl hb
  let A := fun u => -rate k * c (T-u)
  have ca : Continuous A := continuous_const.mul (cc.comp (continuous_const.sub continuous_id))
  have ab : T-P.t b ≤ T-P.t 0 :=
    sub_le_sub_left ((P.monotone cl) P.start (Ioc_subset_Icc_self hb) hb.1).le T
  have inside (u : ℝ) (hu : u ∈ Ioo (T-P.t b) (T-P.t 0)) :
      T-u ∈ Ioo (P.t 0) (P.t b) :=
    ⟨by linarith only [hu.2],by linarith only [hu.1]⟩
  have da (u : ℝ) (hu : u ∈ Ioo (T-P.t b) (T-P.t 0)) :
      HasDerivAt A (rate k / P.ρ (c (T-u)) ^ 4) u := by
    have h := ((d _ (inside u hu)).2.2.comp u ((hasDerivAt_id' u).const_sub T)).const_mul (-rate k)
    simpa only [A,neg_mul,mul_neg,mul_one,neg_neg,div_eq_mul_inv,Function.comp_def] using h
  refine old.step (P:=A) (sub_nonneg.mpr ht) ab ca.continuousOn
    (fun u hu => (da u hu).differentiableAt) ?_ ?_
  · intro u hu
    obtain ⟨s,eq,_⟩ := d _ (inside u hu)
    have w := slice _ s
    rw [eq,sub_sub_cancel] at w
    rw [(da u hu).deriv]
    exact w
  · dsimp only [A]
    rw [sub_sub_cancel,sub_sub_cancel,cz,cb]
    have hp : 0 ≤ rate k := by unfold rate; positivity
    exact le_trans (show -rate k*0 - -rate k*b ≤ rate k*b by linarith)
      ((mul_le_mul_of_nonneg_left hb.2 hp).trans_eq (by unfold rate; ring))

theorem start_step (cl : P.Clock) {X : ℝ → ℝ → ℂ} {k b : ℝ}
    (hb : b ∈ Ioc 0 P.S) (slice : P.SliceTest X (P.t b) k b) :
    Windows X (P.t b-P.t 0) (2*((1005/1000)*P.S*k^4)) := by
  have init : Windows X (P.t b-P.t b) 0 := by rw [sub_self]; exact .start
  simpa only [zero_add] using P.advance cl hb le_rfl init slice

end Panel

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.advance
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.start_step
