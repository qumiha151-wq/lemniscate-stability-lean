import LengthGrowth.ActualFlow.ArcScalar

/-! The sine error is a phase shift of the cosine error. Its derivative
recovers the curvature-weighted cosine error exactly. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Rows.Join

def sinError (a b : ℝ) : ℝ :=
  Real.sin (a+b) - Real.sin a - b * Real.cos a

theorem sinError_shift (a b : ℝ) : sinError a b = cosError (a - Real.pi/2) b := by
  rw [sinError,cosError,show a - Real.pi/2 + b = a+b - Real.pi/2 by ring,Real.cos_sub_pi_div_two,
    Real.cos_sub_pi_div_two,Real.sin_sub_pi_div_two]
  ring

theorem sinError_diff (a b c : ℝ) :
    |sinError a b - sinError a c| ≤ (|b| + |c|) * |b-c| := by
  rw [sinError_shift,sinError_shift]
  exact cosError_diff _ _ _

theorem sinError_quad (a b : ℝ) : |sinError a b| ≤ |b| * |b| := by
  rw [sinError_shift]
  exact cosError_quad _ _

theorem sinError_cont {X : Type} [TopologicalSpace X] {f g : X → ℝ} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => sinError (f x) (g x)) s := by
  simp_rw [sinError_shift]
  exact cosError_cont (hf.sub continuousOn_const) hg

theorem sinError_deriv {a b : ℝ → ℝ} {x k f : ℝ}
    (ha : HasDerivAt a (-k) x) (hb : HasDerivAt b (-f) x) :
    HasDerivAt (fun t => sinError (a t) (b t))
      (-(k * cosError (a x) (b x)) - f * (Real.cos (a x + b x) - Real.cos (a x))) x := by
  refine (((ha.add hb).sin.sub ha.sin).sub (hb.mul ha.cos)).congr_deriv ?_
  simp only [Pi.add_apply,cosError]
  ring

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.sinError_diff
#print axioms LengthGrowth.RotatingFront.Rows.Join.sinError_deriv
