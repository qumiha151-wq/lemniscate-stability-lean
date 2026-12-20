import SolitonClassification.Mirror.SignedReturn

/-! # The inflection count and absolute winding determine the magnitude of the short return angle -/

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

structure Counted (N M : ℕ) (p : Profile) : Prop where
  winding : |p.rotation|=N*(2*π)
  count : ∀ s, (Ico s (s+p.c.period) ∩ crossings p.c.k).ncard=2*M

theorem Marked.counted {p : Profile} {σ : ℝ} {N M : ℕ} (v : Marked σ N M p) :
    Counted N M p := by
  refine ⟨?_,v.inflections⟩
  rw [v.rotation,abs_mul,abs_mul,show |σ|=1 by rcases v.sign with rfl|rfl <;> simp,
    one_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (by positivity : 0<2*π)]

theorem cycle_counted {p : Profile} {N M : ℕ} (v : RealCycle p M N) : Counted N M p := by
  refine ⟨?_,v.counts⟩
  rw [Profile.rotation,v.angle,Int.cast_natCast,abs_of_nonneg (by positivity)]

open ShapeMoments.Shooting

theorem image_of_same {p q : Profile} (v : SameCurve p q) :
    Related (range p.X) (range q.X) := by
  obtain ⟨_,_,s,k⟩ := v
  apply (Images.rates _ _).mpr
  refine ⟨false,s,1,one_ne_zero,fun x => ?_⟩
  simpa [ShapeMoments.Shooting.sign,add_comm] using (k x).2.2.symm

def shortTurn (N M : ℕ) : ℝ := N*(2*π)/M

theorem counted_return :
    ∃ R : ℝ, ∀ (p : Profile) (N M : ℕ), R≤p.H → p.TwoRoots → Counted N M p →
      ∃ t, Branch.Returns p t ∧ |t|=shortTurn N M := by
  obtain ⟨R,h⟩ := rational_converse one_pos
  refine ⟨R,fun p N M b k u => ?_⟩
  obtain ⟨t,n,m,w,_,_,i,l,e,y⟩ := h p b k
  have j : n=M := by
    have v := (y 0).symm.trans (u.count 0)
    omega
  subst n
  refine ⟨t,w,(eq_div_iff (by exact_mod_cast i.ne' : (M:ℝ)≠0)).mpr ?_⟩
  rw [mul_comm,←abs_of_nonneg (Nat.cast_nonneg M : (0:ℝ)≤M),←abs_mul,l,←e,u.winding]

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.counted_return
