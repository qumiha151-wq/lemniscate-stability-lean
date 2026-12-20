import SolitonClassification.Mirror.ConjugateData

/-! # Positive representatives of either sign of mirror curvature -/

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

open ShapeMoments.Shooting

structure LongForm (B δ : ℝ) (N M : ℕ) (p : Profile) : Prop where
  high : B≤p.H
  stress : δ≤p.minimumStress
  counted : Counted N M p
  long : ¬p.TwoRoots

namespace LongForm
variable {B δ : ℝ} {N M : ℕ} {p : Profile} {s : ℝ} (v : LongForm B δ N M p)
include v

theorem positive (m : MirrorPoint p.X s) (u : 0<p.c.k s) :
    LongMark B δ N M p (slowAt p s) ∧ p.slow.w (slowAt p s)=relativeStress p s := by
  refine ⟨⟨v.high,v.stress,v.counted,v.long,?_⟩,?_⟩
  · constructor <;> rw [recovered_time] <;> assumption
  rw [Origin.stress,recovered_time]

theorem conjugated : LongForm B δ N M (conjugate p) :=
  ⟨by rw [Conj.height];exact v.high,by rw [Conj.floor];exact v.stress,
    Conj.counted p v.counted,Conj.nonshort p v.long⟩

theorem representative (m : MirrorPoint p.X s) {κ σ : ℝ}
    (i : Sign κ) (c : 0<κ*p.c.k s) (r : p.rotation=σ*N*(2*π)) :
    ∃ q x, Equivalent p q ∧ LongMark B δ N M q x ∧ q.slow.w x=relativeStress p s ∧
      q.rotation=κ*σ*N*(2*π) := by
  rcases i with rfl|rfl
  · obtain ⟨u,w⟩ := v.positive m (by rwa [one_mul] at c)
    exact ⟨p,_,Related.refl _,u,w,by rw [one_mul,r]⟩
  rw [neg_one_mul] at c
  obtain ⟨u,w⟩ := v.conjugated.positive (Conj.mirror p m) c
  exact ⟨conjugate p,_,Conj.related p,u,w.trans (Conj.stress p s),by rw [Conj.angle,r];ring⟩

end LongForm

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.LongForm.representative
