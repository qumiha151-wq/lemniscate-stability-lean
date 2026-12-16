import SolitonClassification.ArcReframe

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Marked
variable (i : Direction) (m : Marked)

theorem signed_fit :
    Fits (reframe i m.curve) m.dil (hand i*m.rot) m.vx (hand i*m.vy) := by
  intro t
  have k := m.fits (way i*t)
  rw [ClosedUnitFrenetCurve.positionForce_eq] at k ⊢
  simp only [reframe,ClosedUnitFrenetCurve.force,ClosedUnitFrenetCurve.normalSupport,
    ClosedUnitFrenetCurve.tangentSupport] at k ⊢
  have a : hand i ^3=hand i := by rw [pow_succ,hand_sq,one_mul]
  have b : way i ^3=way i := by rw [pow_succ,way_sq,one_mul]
  rw [mul_pow,mul_pow,a,b]
  ring_nf
  rw [a]
  linear_combination hand i*way i*k

def signed : Marked :=
  ⟨reframe i m.curve,m.dil,hand i*m.rot,m.vx,hand i*m.vy,signed_fit i m⟩

theorem signed_along (s : ℝ) :
    (signed i m).along s=way i*m.along (way i*s) := by
  simp only [along,ax,ay,signed,reframe]
  ring_nf
  rw [hand_sq]
  ring

theorem signed_across (s : ℝ) :
    (signed i m).across s=hand i*(way i*m.across (way i*s)) := by
  simp only [across,ax,ay,signed,reframe]
  ring_nf
  rw [show hand i^3=hand i by rw [pow_succ,hand_sq,one_mul]]
  ring

theorem signed_reduced (r : m.Reduced) : (signed i m).Reduced := by
  intro h
  have f : (signed i m).curve.v = fun _ => 0 := funext (flat_iff_v.mp h)
  have g : m.FlatBend := by
    apply flat_iff_v.mpr
    intro s
    have v : hand i*m.curve.v (way i*(way i*s))=0 := congrFun f (way i*s)
    rw [twice] at v
    exact (mul_eq_zero.mp v).resolve_left (sign_ne _)
  change hand i*m.rot=0
  rw [r g,mul_zero]

theorem signed_standard (d : m.Standard) {s : ℝ} (e : (signed i m).TopAt s) :
    ((signed i m).shift s one_pos).Standard :=
  standard_shift one_pos (by rw [one_pow]; exact d.scale.symm) e (signed_reduced i m d.reduced)

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.signed_fit
#print axioms ClosedSimilarity.ShapeMoments.Shooting.signed_along
#print axioms ClosedSimilarity.ShapeMoments.Shooting.signed_across
#print axioms ClosedSimilarity.ShapeMoments.Shooting.signed_reduced
#print axioms ClosedSimilarity.ShapeMoments.Shooting.signed_standard
