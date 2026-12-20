import SolitonClassification.Reflection.RadiusSweep

/-! # Bezout reduction to the angular mesh of a primitive closed period -/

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

theorem integer_step {f : ℝ → ℂ} {α : ℝ} (h : ∀ t, f (t+2)=spin α*f t)
    (k : ℤ) (t : ℝ) : f (t+k*2)=spin (k*α)*f t := by
  induction k using Int.induction_on with
  | zero => simp [spin_zero]
  | succ j ih =>
    push_cast at ih ⊢
    rw [add_mul,add_mul,one_mul,one_mul,←add_assoc,h,ih,spin_add];ring
  | pred j ih =>
    push_cast at ih ⊢
    rw [sub_mul,sub_mul,one_mul,one_mul,←add_sub_assoc]
    have v := h (t+ -(j:ℝ)*2-2)
    rw [sub_add_cancel,ih] at v
    apply mul_left_cancel₀ (show spin α≠0 from norm_ne_zero_iff.mp (by rw [spin_unit];norm_num))
    rw [←v,←mul_assoc,mul_comm (spin α),spin_sub]

theorem mesh {m n : ℕ} {α : ℝ} (h : RationalTurn α m n) (k : ℤ) :
    ∃ i : ℤ, spin (k*(2*π/n))=spin (i*α) := by
  obtain ⟨u,v,w⟩ := h.2.2.1.isCoprime
  have j : 0<(n:ℝ) := by exact_mod_cast h.2.1
  have r : (u:ℝ)*m+(v:ℝ)*n=1 := by exact_mod_cast w
  have t : spin ((k*v:ℤ)*(2*π))=1 := spin_integral.mpr ⟨k*v,rfl⟩
  refine ⟨k*u,?_⟩
  have e : (k:ℝ)*(2*π/n)=((k*u:ℤ):ℝ)*α+((k*v:ℤ):ℝ)*(2*π) := by
    rw [h.2.2.2]
    push_cast
    field_simp
    linear_combination -(k:ℝ)*r
  rw [e,spin_add,t,mul_one]

end Rings

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Rings.integer_step
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Rings.mesh
