import SolitonClassification.Sheets.ReturnPassage

/-! # Remove complete geometric periods and their exact angle increments -/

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
variable {p : Profile} (g : p.slow.Chart)

theorem duration_add (p : Profile) (i j : ℕ) :
    Cycles.duration p (i+j)=Cycles.duration p i+Cycles.duration p j := by
  simp [Cycles.duration,add_mul]

theorem frame_many {M : ℕ} (u : p.Runs g p.length M) (l : ℕ) (x a : ℝ) :
    frameAt g (a+l*p.rotation) (Cycles.duration p (l*M)+x)=frameAt g a x := by
  induction l with
  | zero => simp [Cycles.duration]
  | succ l h =>
    rw [Nat.succ_mul,duration_add,show Cycles.duration p (l*M)+Cycles.duration p M+x=
      (Cycles.duration p (l*M)+x)+Cycles.duration p M by ring,frame_period g u,Nat.cast_succ,
      add_mul,one_mul,←add_assoc,frame_offset g (a+l*p.rotation),h]
    ext <;> simp [addAngle]

namespace Series

def Closes (s : Series) (m : ℕ → ℕ) (b : ℕ → ℝ) (D r : ℕ) :=
  ∀ᶠ n in atTop, ∃ M l : ℕ, (s.p n).Runs (s.g n) (s.p n).length M ∧
    D*m n=l*M+r ∧ D*b n=l*(s.p n).rotation

theorem Closes.remove {s : Series} {m : ℕ → ℕ} {b : ℕ → ℝ} {D r : ℕ}
    (u : s.Closes m b D r) (a d : ℕ → ℝ) :
    s.atFrame (angleSum a b D) (s.nextWave d (times D m)) =ᶠ[atTop]
      s.atFrame a (s.nextWave d (fun _ => r)) := by
  filter_upwards [u] with n j
  obtain ⟨M,l,t,h,k⟩ := j
  rw [atFrame,nextWave,angleSum,k,times,h,duration_add,add_assoc,frame_many (s.g n) t]
  rfl

end Series
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Closes.remove
