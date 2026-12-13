import LengthGrowth.ActualFlow.LoopCell
import LengthGrowth.ActualFlow.LoopJoint

/-! Odd reflection at both ends for the tangential drift. The initial
sign is odd and changes at each spatial differentiation. -/

noncomputable section
open Set
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join

theorem arcFold_of_strip {a T : ℝ} {f : ℝ → ℝ → ℝ} (h : ∀ n, Strip a T n true true f)
    {t : ℝ} (ht : t ∈ Icc a T) :
    ContDiff ℝ ∞ (arcFold 1 (f t)) ∧ ∀ n : ℕ,
      iteratedDeriv n (arcFold 1 (f t)) = arcFold (n+1) (stripJet f n t) := by
  have he (n : ℕ) (ho : Odd (n+1)) : stripJet f n t 0 = 0 ∧ stripJet f n t 1 = 0 := by
    have hn : Even n := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp ho)
    have hs := ((h n).jet le_rfl).base
    exact ⟨hs.left (by simp [hn]) t ht,hs.right (by simp [hn]) t ht⟩
  have hd (n : ℕ) (z : ℝ) :
      HasDerivAt (arcFold (n+1) (stripJet f n t))
        (arcFold (n+1+1) (stripJet f (n+1) t) z) z :=
    arcFold_deriv ((h (n+1)).has_jet (Nat.lt_succ_self n) t ht)
      (fun ho => (he n ho).1) (fun ho => (he n ho).2)
      (fun ho => (he (n+1) ho).1) (fun ho => (he (n+1) ho).2) z
  have hj (n : ℕ) :
      iteratedDeriv n (arcFold 1 (f t)) = arcFold (n+1) (stripJet f n t) := by
    induction n with
    | zero => rw [iteratedDeriv_zero,stripJet_zero]
    | succ n ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun z => (hd n z).deriv
  refine ⟨?_,hj⟩
  apply contDiff_of_differentiable_iteratedDeriv (n := (⊤ : ℕ∞))
  intro n _
  rw [hj]
  exact fun z => (hd n z).differentiableAt

namespace UnitFlow
variable {t R ω₀ : ℝ} {l : ℝ → ℝ} {W : LoopData} {Q : ℝ → ℝ → ℝ}
variable (h : UnitFlow R ω₀ l W Q)
include h

theorem loopA_smooth (ht : 0 < t) : ContDiff ℝ ∞ (loopA l W t) :=
  (arcFold_of_strip (h.arcA_strip ht le_rfl) (show t ∈ Icc t t from ⟨le_rfl,le_rfl⟩)).1

theorem loopA_jet (ht : 0 < t) (n : ℕ) :
    iteratedDeriv n (loopA l W t) = arcFold (n+1) (stripJet (arcA l W) n t) :=
  (arcFold_of_strip (h.arcA_strip ht le_rfl) (show t ∈ Icc t t from ⟨le_rfl,le_rfl⟩)).2 n

theorem loopA_joint (n : ℕ) :
    LoopLocal (fun t z => iteratedDeriv n (loopA l W t) z) := by
  have hf : ArcLocal (stripJet (arcA l W) n) :=
    fun _ _ ha hT => ((h.arcA_strip ha hT n).jet le_rfl).base.cont
  have hc : LoopLocal (fun r => arcFold (n+1) (stripJet (arcA l W) n r)) := by
    apply hf.fold_cont
    intro r hr
    rw [← h.loopA_jet hr n]
    exact (contDiff_infty.mp (h.loopA_smooth hr) n).continuous_iteratedDeriv' n
  intro a T ha hT
  apply (hc ha hT).congr
  intro p hp
  exact congrFun (h.loopA_jet (ha.trans_le hp.1.1) n) p.2

theorem loopA_local : LoopLocal (loopA l W) := by
  simpa only [iteratedDeriv_zero] using h.loopA_joint 0

#print axioms arcFold_of_strip
#print axioms loopA_smooth
#print axioms loopA_jet
#print axioms loopA_joint
#print axioms loopA_local

end UnitFlow
end LengthGrowth.RotatingFront.Rows.Join
