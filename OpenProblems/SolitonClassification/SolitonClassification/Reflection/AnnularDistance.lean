import SolitonClassification.Reflection.MeshRadius

/-! # An explicit two-sided Hausdorff bound from a single quadrant -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Rings
open Axes Oval

theorem radii {p : Journey} {q : Profile} (e : q.X=p.curve) (t : ℝ) :
    ∃ y∈Icc (0:ℝ) 1, ‖scene p q t‖=‖scene p q y‖ :=
  Hits.range_even (f:=fun s => ‖scene p q s‖)
    (fun x => by simp only [scene_step e,rotate_norm])
    (fun x b => by rw [scene_flip e b,norm_neg,Complex.norm_conj]) t

theorem comparison {a : ℝ} (i : a∈Ioo (0:ℝ) 1)
    {p : Journey} {q : Profile} (e : q.X=p.curve)
    {m n : ℕ} (h : RationalTurn p.turn m n) {ε : ℝ} (v : 0<ε)
    (w : ∀ t∈Icc (0:ℝ) 1, dist (Oval.trace a t) (scene p q t)<ε) :
    Metric.hausdorffDist (range (drawing q)) (annulus a)≤π/n*D+ε := by
  rw [drawing_range p q]
  have r : 0≤π/(n:ℝ)*D := mul_nonneg (by positivity) D_pos.le
  apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ ⟨t,rfl⟩
    obtain ⟨x,b,c⟩ := radii e t
    obtain ⟨θ,k⟩ := rotate_to c.symm
    refine ⟨spin θ*Oval.trace a x,?_,?_⟩
    · change ‖_‖∈Icc (D*a) D
      rw [rotate_norm];exact radial i _
    rw [←k,rotate_dist,dist_comm]
    exact (w x b).le.trans (le_add_of_nonneg_left r)
  intro z b
  obtain ⟨t,l,θ,k⟩ := sweep i.1 b
  obtain ⟨y,j,u⟩ := orbit_distance h (scene_step e) θ t (z:=Oval.trace a t) (radial i _).2
  rw [k] at u
  exact ⟨y,j,u.trans (add_le_add_right (w t l).le _)⟩

end Rings

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Rings.comparison
