import SolitonClassification.Ray.PeriodClosure

/-! # Smoothness on the real line from the support equations alone -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Shot

variable (x : Shot)

private theorem lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f g : ℝ → E} (h : ∀ t, HasDerivAt f (g t) t) (u : ContDiff ℝ n g) :
    ContDiff ℝ (n+1:ℕ) f := by
  rw [Nat.cast_add,Nat.cast_one]
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun s => (h s).differentiableAt, by simp, ?_⟩
  rwa [show deriv f = g from funext fun s => (h s).deriv]

theorem regular (n : ℕ) :
    ContDiff ℝ n x.k ∧ ContDiff ℝ n x.v ∧ ContDiff ℝ n x.F ∧ ContDiff ℝ n x.G ∧
    ContDiff ℝ n x.θ ∧ ContDiff ℝ n x.T ∧ ContDiff ℝ n x.X := by
  induction n with
  | zero =>
    have c {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
        (h : ∀ t, HasDerivAt f (g t) t) : ContDiff ℝ 0 f :=
      contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (h t).continuousAt)
    exact ⟨c x.dk,c x.dv,c x.dF,c x.dG,c x.turn,c x.dT,c x.dX⟩
  | succ n h =>
    obtain ⟨k,v,f,g,_,t,_⟩ := h
    refine ⟨lift x.dk v,lift x.dv (f.sub ((k.pow 3).div_const 2)),lift x.dF (k.mul g),
      lift x.dG (contDiff_const.sub (k.mul f)),lift x.turn k,lift x.dT ?_,lift x.dX t⟩
    exact ((Complex.ofRealCLM.contDiff.comp k).mul contDiff_const).mul t

theorem smooth : ContDiff ℝ ∞ x.X :=
  contDiff_infty.mpr (fun n => (x.regular n).2.2.2.2.2.2)

theorem k_smooth : ContDiff ℝ ∞ x.k :=
  contDiff_infty.mpr (fun n => (x.regular n).1)

end Shot

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Shot.smooth
#print axioms ClosedSimilarity.Limits.Ray.Shot.k_smooth
