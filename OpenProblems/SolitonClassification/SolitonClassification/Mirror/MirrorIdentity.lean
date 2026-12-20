import SolitonClassification.Mirror.SignedWind

/-! # The first reflection extends to the entire arclength line -/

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

def Vertical (f : ℝ → ℂ) := ∀ t, f (-t)= -conj (f t)

theorem global_flip {f : ℝ → ℂ} {α : ℝ} (e : ∀ t, f (t+2)=spin α*f t)
    (u : ∀ t∈Icc (0:ℝ) 1, f (-t)= -conj (f t)) : Vertical f := by
  let P (t : ℝ) := f (-t)= -conj (f t)
  have a (s : ℝ) : f (-(s+2))=conj (spin α)*f (-s) := by
    have i := e (-(s+2))
    rw [show -(s+2)+2= -s by ring] at i
    rw [i,←mul_assoc,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,spin_unit,one_pow,
      Complex.ofReal_one,one_mul]
  have c : Function.Periodic P 2 := by
    intro t
    apply propext
    unfold P
    rw [a,e,map_mul,←mul_neg,mul_right_inj' ((map_ne_zero (starRingEnd ℂ)).mpr
      (show spin α≠0 from Complex.exp_ne_zero _))]
  have b (s : ℝ) (i : s∈Icc (0:ℝ) 1) : P (-s)=P s := by
    apply propext
    apply iff_of_true _ (u s i)
    simp only [P,neg_neg,u s i,map_neg,starRingEnd_self_apply]
  intro s
  obtain ⟨r,j,y⟩ := Hits.range_even c b s
  exact Eq.mp y.symm (show P r from u r j)

theorem vertical (p : Journey) : Vertical p.curve := by
  have k := global_flip (Oval.advanced p) (fun _ i => Oval.flipped p i)
  intro t
  have z : p.parameter (-t)= -p.parameter t := by
    apply p.clock.injective
    rw [p.clock_neg,Journey.parameter,p.clock.apply_symm_apply,p.clock.apply_symm_apply]
  rw [Journey.curve,Function.comp_apply,Function.comp_apply,z]
  have e := k (p.parameter t)
  rw [Oval.pos,Oval.pos,map_div₀,Complex.conj_ofReal,←neg_div] at e
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr p.Rp.ne')).mp e

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.global_flip
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.vertical
