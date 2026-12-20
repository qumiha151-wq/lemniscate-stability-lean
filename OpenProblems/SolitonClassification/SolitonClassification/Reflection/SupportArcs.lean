import SolitonClassification.Reflection.UniformSeparation

/-! # The least support return without assuming rational closure -/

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

namespace Series

def Returns (p : Journey) (L : ℝ) :=
  0<L ∧ Function.Periodic p.k L ∧ Function.Periodic p.v L ∧
    Function.Periodic (fun s => p.curve s*conj (p.tangent s)) L

structure Exact (p : Journey) (j : ℕ) : Prop where
  shortest : IsLeast {L | Returns p L} p.length
  rotates : ∀ s, p.curve (s+p.length)=spin p.turn*p.curve s
  turn : (∫ s in (0:ℝ)..p.length, p.k s)=p.turn
  zeros : ∀ t, (Ico t (t+p.length) ∩ {x|p.k x=0}).Finite ∧
    (Ico t (t+p.length) ∩ {x|p.k x=0}).ncard=2*j
  simple : ∀ s, p.k s=0 → p.v s≠0
  law : ∀ s, p.acc s+p.k s^3/2=
    -(-(p.curve s).re*(p.tangent s).im+(p.curve s).im*(p.tangent s).re)

theorem support {p : Journey} (i : p.Primitive) : Exact p p.j := by
  refine ⟨⟨⟨p.length_pos,p.k_step,p.v_step,p.projection_step⟩,?_⟩,p.curve_step,?_,?_,
    p.simple,fun x => p.dilation (p.parameter x)⟩
  · intro L b
    obtain ⟨n,k,w⟩ := i _ b.1 b.2.1
    rw [w];exact le_mul_of_one_le_left p.length_pos.le (by exact_mod_cast k)
  · simpa using p.total 1
  intro t
  simpa only [Nat.cast_one,one_mul,mul_one] using p.counts
    (Z:={x | p.k x=0}) (fun _ h => h.1) Subset.rfl 1 t

theorem exact_near {a : ℝ} (i : a∈Ioo (0:ℝ) 1) :
    ∀ᶠ x in near a, Smooth x.1 x.2 ∧ Exact (branch x.1 x.2) x.1 := by
  filter_upwards [smooth_near i,primitive_near i] with x c h
  have r := support h
  rw [c.selected.1] at r
  exact ⟨c,r⟩

end Series

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Series.support
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Series.exact_near
