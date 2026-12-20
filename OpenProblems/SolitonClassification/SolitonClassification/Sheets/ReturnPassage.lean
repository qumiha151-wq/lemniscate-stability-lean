import SolitonClassification.Sheets.CommuteWaves

/-! # Unipotent long-segment maps for integral multiples of the ellipse period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
namespace Series

variable {s : Series} {m : ℕ → ℕ} {b : ℕ → ℝ} {σ t θ : ℝ}

theorem return_passage (h : Sign σ) (i : 0<t) {k : ℕ}
    (y : s.Many m (elapsedAt (2*k) t)) (u : Tendsto b atTop (𝓝 (σ*(k*π)))) (θ : ℝ) :
    ∃ G A B, s.Passage θ m b (initialFrame σ t) (initialFrame σ t) G A B ∧ Unipotent A := by
  obtain ⟨F,v⟩ := prepare h i θ (elapsedAt (2*k) t)
  have e := passage y u v
  have r : F (seed σ t (elapsedAt (2*k) t)) ⊤-(0,σ*(k*π))=initialFrame σ t := by
    rw [v.model h i,spin_end _ i]
    simp [Prod.mk_sub_mk,initialFrame]
  change F (Cycles.center (elapsedAt (2*k) t),initialFrame σ t) ⊤-_= _ at r
  rw [r] at e
  exact ⟨_,_,_,e,v.unipotent h i⟩

def times (k : ℕ) (m : ℕ → ℕ) (n : ℕ) := k*m n
def angleSum (a b : ℕ → ℝ) (k : ℕ) (n : ℕ) := a n+k*b n

variable {a d : ℕ → ℝ} {z : Frame} {G : ℕ → Frame → Frame}
    {A : Frame →L[ℝ] Frame} {B : Frame → Frame}
    (v : s.Passage θ m b z z G A B) (f : s.Sampled d θ)
    (h : Tendsto (s.atFrame a d) atTop (𝓝 z))
include v f h

theorem Passage.repeat_eq (k : ℕ) :
    (fun n => (G n)^[k] (s.atFrame a d n)) =ᶠ[atTop]
      s.atFrame (angleSum a b k) (s.nextWave d (times k m)) ∧
    Tendsto (s.atFrame (angleSum a b k) (s.nextWave d (times k m))) atTop (𝓝 z) := by
  induction k with
  | zero =>
    have i : angleSum a b 0=a := by ext;simp [angleSum]
    have l : s.nextWave d (times 0 m)=d := by ext;simp [nextWave,times,Cycles.duration]
    simp [i,l,h]
  | succ k r =>
    have i : angleSum a b (k+1)=angleSum a b k+b := by
      ext n
      simp [angleSum,add_mul,add_assoc]
    have j : times (k+1) m=fun n => times k m n+m n := by ext;simp [times,add_mul]
    rw [i,j,←s.advance_add]
    have y := s.next_launch f (times k m)
    refine ⟨?_,v.target y r.2⟩
    filter_upwards [r.1,v.follow y r.2] with n u w
    rw [Function.iterate_succ_apply',u,w]

end Series
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.return_passage
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Passage.repeat_eq
