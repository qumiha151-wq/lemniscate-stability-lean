import SolitonClassification.Mirror.SelfChanges

/-! # Curvature periods are exactly support periods at unit physical scale -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

theorem direct {p : Profile} {t : ℝ} (k : Function.Periodic p.c.k t) :
    Change p p 1 t 1 where
  sign := .inl rfl
  rate := one_ne_zero
  law x := by rw [one_mul,one_mul,one_mul,add_comm,k]

theorem support_iff (p : Profile) {u : ℝ} (i : 0<u) :
    p.SupportLap u ↔ Function.Periodic p.c.k (p.A*u) := by
  refine ⟨fun v => v.k,fun k => ⟨i,k,?_,?_,?_⟩⟩
  · intro s
    simpa only [one_pow,one_mul,add_comm (p.A*u)] using ((direct k).slope s).symm
  · intro s
    simpa only [one_mul,add_comm (p.A*u)] using ((direct k).frame s).2.symm
  intro s
  simpa only [one_mul,add_comm (p.A*u)] using ((direct k).frame s).1.symm

theorem reverse {p : Profile} {s : ℝ} (k : EvenAt p.c.k s) :
    Change p p (-1) (2*s) (-1) where
  sign := .inr rfl
  rate := by norm_num
  law x := by
    have y := k (x-s)
    rw [add_sub_cancel,show s-(x-s)=2*s+ -1*x by ring] at y
    rw [y,neg_one_mul,neg_one_mul,neg_neg]

theorem pure_at {p : Profile} {s : ℝ} (k : EvenAt p.c.k s) : p.b=0 ∧ p.a=1 := by
  have i := (reverse k).rotation
  have j : p.b=0 := by linarith
  refine ⟨j,?_⟩
  rcases p.normalized with v|v
  · apply (sq_eq_sq₀ p.ap.le zero_le_one).mp
    rw [j] at v
    linarith
  exact v

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.support_iff
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.pure_at
