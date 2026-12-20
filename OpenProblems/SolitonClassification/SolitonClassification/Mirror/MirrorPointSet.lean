import SolitonClassification.Mirror.ArclengthMirrors

/-! # The geometric mirror marks form precisely the half-lattice -/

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

theorem repeat_integer {f : ℝ → ℂ} {L β : ℝ}
    (h : ∀ x, f (x+L)=spin β*f x) (m : ℤ) (x : ℝ) :
    f (x+m*L)=spin (m*β)*f x := by
  rcases le_total 0 m with i|i
  · rw [←Int.toNat_of_nonneg i,Int.cast_natCast]
    exact repeat_spin h _ _
  let n := (-m).toNat
  have b : (m:ℝ)= -(n:ℝ) := by
    unfold n
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (neg_nonneg.mpr i),Int.cast_neg,neg_neg]
  have q := repeat_spin h n (x+ -(n*L))
  rw [add_assoc,neg_add_cancel,add_zero] at q
  rw [b,neg_mul,neg_mul,q,←mul_assoc,←spin_add,neg_add_cancel,spin_zero,one_mul]

theorem reflection_at (p : Journey) {s : ℝ} {m : ℤ} (i : 2*s=m*p.length) :
    MirrorPoint p.curve s := by
  refine ⟨-spin (m*p.turn),by rw [norm_neg,spin_unit],fun x => ?_⟩
  rw [show s-x= -(s+x)+m*p.length by rw [←i];ring,
    repeat_integer p.curve_step,vertical p,mul_neg,neg_mul]

theorem Wind.center_iff {σ : ℝ} {N M d : ℕ} {p : Journey} (w : Wind σ N M d p)
    (h : p.Primitive) {s : ℝ} : MirrorPoint w.actual.X s ↔ EvenAt p.k s := by
  refine ⟨fun k => k.even,fun k => ?_⟩
  obtain ⟨_,e⟩ := (periods_iff p h).mp ((even_iff p).mp k)
  rw [w.position]
  exact reflection_at _ e

theorem Wind.exact_marks {σ : ℝ} {N M d : ℕ} {p : Journey} (w : Wind σ N M d p)
    (h : p.Primitive) :
    Ico 0 p.length ∩ {s | MirrorPoint w.actual.X s}=({0,p.length/2}:Set ℝ) := by
  rw [←two_centers _ h]
  exact congrArg (Ico 0 p.length ∩ ·) (Set.ext fun _ => w.center_iff h)

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.reflection_at
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Wind.exact_marks
