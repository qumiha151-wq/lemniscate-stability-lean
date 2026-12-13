import LengthGrowth.ActualFlow.SmoothRows
import LengthGrowth.ActualFlow.SmoothPair
import LengthGrowth.ActualFlow.SmoothSwap

/-! Raising the joint regularity by one order while retaining all
spatial derivatives. The time equation is used only at positive times. -/

noncomputable section
open Set
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join

variable {n : ℕ} {f g : ℝ → ℝ → ℝ}

theorem AllSpace.start_rows (hf : AllSpace f) : SmoothRows 0 f := by
  intro k
  refine ⟨hf,fun i _ => ?_⟩
  unfold JointOrder
  rw [Nat.cast_zero,contDiffOn_zero]
  exact (hf.jet_cont i).continuousOn

theorem smooth_upgrade (hf : SmoothRows n f) (hg : SmoothRows n g)
    (hd : ∀ t, 0 < t → ∀ z, HasDerivAt (fun r => f r z) (g t z) t) :
    SmoothRows (n+1) f := by
  intro k
  refine ⟨(hf k).space,fun i hi => ?_⟩
  have h₀ := (hf k).space
  have h₁ := (hg k).space
  refine smooth_pair (n := n) (a := (0:ℝ))
    (g := fun t => iteratedDeriv i (g t)) (h := fun t => iteratedDeriv (i+1) (f t))
    (fun _ ht => smooth_swap h₀ h₁ hd i ht) ?_ ((hg k).joint i hi)
    ((hf (k+1)).joint (i+1) (Nat.succ_le_succ hi))
  intro t _ z
  rw [iteratedDeriv_succ]
  exact ((contDiff_infty.mp (h₀.smooth t) (i+1)).differentiable_iteratedDeriv i
    (by exact_mod_cast Nat.lt_succ_self i) z).hasDerivAt

theorem smooth_finish (hf : ∀ n, SmoothRows n f) :
    ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) := by
  apply (contDiffOn_iff_forall_nat_le (n := (⊤ : ℕ∞))).mpr
  intro n _
  exact (hf n 0).base

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.start_rows
#print axioms LengthGrowth.RotatingFront.Rows.Join.smooth_upgrade
#print axioms LengthGrowth.RotatingFront.Rows.Join.smooth_finish

