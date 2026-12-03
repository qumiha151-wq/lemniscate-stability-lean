import SolitonClassification.IndependentRowsFit

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ClosedSimilarity.IntrinsicRecognition

theorem unique_germ_fit {f g h : ℝ→ℝ} (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g)
    {A B C D x : ℝ} {i j : ℕ} (rank : rowMinor f g i j x≠0)
    (one : h=ᶠ[𝓝 x] fun y=>A*f y+B*g y) (two : h=ᶠ[𝓝 x] fun y=>C*f y+D*g y) :
    A=C ∧ B=D := by
  have hrow (n : ℕ) : (A-C)*iteratedDeriv n f x+(B-D)*iteratedDeriv n g x=0 := by
    linear_combination linear_derivatives df dg two n - linear_derivatives df dg one n
  have ac : (A-C)*rowMinor f g i j x=0 := by
    unfold rowMinor
    linear_combination iteratedDeriv j g x*hrow i - iteratedDeriv i g x*hrow j
  have bd : (B-D)*rowMinor f g i j x=0 := by
    unfold rowMinor
    linear_combination iteratedDeriv i f x*hrow j - iteratedDeriv j f x*hrow i
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ac).resolve_right rank),
    sub_eq_zero.mp ((mul_eq_zero.mp bd).resolve_right rank)⟩

/-- The witnessing derivative row indices may change with position. -/
theorem global_coefficients {f g h : ℝ→ℝ} (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g)
    (dh : ContDiff ℝ ∞ h) (W : ∀s,wronskian f g h s=0) (rank : ∀s,∃ i j,rowMinor f g i j s≠0) :
    ∃ A B : ℝ, ∀x,h x=A*f x+B*g x := by
  have localFit (s : ℝ) : ∃ A B : ℝ,h=ᶠ[𝓝 s] fun x=>A*f x+B*g x := by
    obtain ⟨i,j,nz⟩:=rank s
    exact independent_rows_fit df dg dh W nz
  choose A B fit using localFit
  have constant_near (x : ℝ) : ∀ᶠ y in 𝓝 x, A y=A x ∧ B y=B x := by
    filter_upwards [(fit x).eventually_nhds] with y hy
    obtain ⟨i,j,nz⟩:=rank y
    exact unique_germ_fit df dg nz (fit y) hy
  have dA (x : ℝ) : HasDerivAt A 0 x := (hasDerivAt_const x (A x)).congr_of_eventuallyEq
    ((constant_near x).mono fun _ h=>h.1)
  have dB (x : ℝ) : HasDerivAt B 0 x := (hasDerivAt_const x (B x)).congr_of_eventuallyEq
    ((constant_near x).mono fun _ h=>h.2)
  refine ⟨A 0,B 0,?_⟩
  intro x
  have ac:=isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun r _=>(dA r).differentiableAt.differentiableWithinAt) (fun r _=>(dA r).deriv) (mem_univ x) (mem_univ 0)
  have bc:=isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun r _=>(dB r).differentiableAt.differentiableWithinAt) (fun r _=>(dB r).deriv) (mem_univ x) (mem_univ 0)
  simpa only [ac,bc] using (fit x).self_of_nhds

#print axioms global_coefficients
end ClosedSimilarity.IntrinsicRecognition
