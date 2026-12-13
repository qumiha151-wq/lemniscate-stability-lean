import Migration.LocalPhysical

noncomputable section
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate
set_option backward.isDefEq.respectTransparency false

theorem real_dx (p : Series) (y x : ℝ) :
    HasDerivAt (realVal p y) (realVal (dx p) y x) x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (val_dx p y x)

/-- Three comparisons for the full series F and the retained series q.
Both series omit the constant half turn. -/
structure Truncation (S : ℝ) (F q : Series) : Prop where
  angle : sizeS (diffS F q) ≤ tol
  energy : S * (sizeS (dx (dx (diffS F q))) *
      (2 * sizeS (dx (dx q)) + sizeS (dx (dx (diffS F q)))) +
      2 * sizeS (dx (diffS F q)) *
        (sizeS (dx q) + sizeS (dx (diffS F q)))^3) ≤ tol
  product : S * (sizeS (dx (diffS F q)) *
      (sizeS (dx (dx q)) + sizeS (dx (dx (diffS F q)))) +
      sizeS (dx q) * sizeS (dx (dx (diffS F q)))) ≤ tol

variable {S : ℝ} {F q : Series}

private theorem split_angle {y : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x, f x = realVal F y x + Real.pi) (q : Series) :
    f = fun x => realVal (diffS F q) y x + realVal q y x + Real.pi := by
  funext x
  simp only [hf,realVal,val_diffS,Complex.sub_re,sub_add_cancel]

def Truncation.approx (h : Truncation S F q) {y : ℝ} (hy : |y| ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ x, f x = realVal F y x + Real.pi) :
    Approx S f (realVal (dx q) y) (realVal (dx (dx q)) y) := by
  have d : deriv f = fun x => realVal (dx (diffS F q)) y x + realVal (dx q) y x := by
    rw [split_angle hf q]
    exact funext fun x => (((real_dx (diffS F q) y x).add (real_dx q y x)).add_const
      Real.pi).deriv
  have dd : deriv (deriv f) = fun x =>
      realVal (dx (dx (diffS F q))) y x + realVal (dx (dx q)) y x := by
    rw [d]
    exact funext fun x => ((real_dx (dx (diffS F q)) y x).add (real_dx (dx q) y x)).deriv
  refine ⟨sizeS (dx q), sizeS (dx (dx q)), sizeS (dx (diffS F q)),
    sizeS (dx (dx (diffS F q))), ?_, ?_, fun x _ => real_bound _ hy x,
    fun x _ => real_bound _ hy x, h.energy, h.product⟩
  · intro x _
    rw [iteratedDeriv_one,d,add_sub_cancel_right]
    exact real_bound _ hy x
  · intro x _
    rw [show 2 = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,dd,add_sub_cancel_right]
    exact real_bound _ hy x

theorem Truncation.phase (h : Truncation S F q) {y : ℝ} (hy : |y| ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ x, f x = realVal F y x + Real.pi) (x : ℝ) :
    |f x - (realVal q y x + Real.pi)| ≤ tol := by
  simp only [split_angle hf q,add_assoc,add_sub_cancel_right]
  exact (real_bound _ hy x).trans h.angle

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.real_dx
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.Truncation.approx
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.Truncation.phase
