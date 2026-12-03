import SolitonClassification.ScalarReflection

noncomputable section
namespace ClosedSimilarity.ScalarReconstruction
set_option backward.isDefEq.respectTransparency false

private theorem deriv_negative (k : ℝ→ℝ) : deriv (fun s=> -k s)=fun s=> -deriv k s := by
  funext s
  exact deriv.fun_neg

private theorem force_negative (k : ℝ→ℝ) : force (fun s=> -k s)=fun s=> -force k s := by
  funext s
  simp only [force,deriv_negative]
  ring

private theorem deriv_translate (k : ℝ→ℝ) (c : ℝ) :
    deriv (fun s=>k (s+c))=fun s=>deriv k (s+c) := funext fun s=>deriv_comp_add_const k c s

private theorem force_translate (k : ℝ→ℝ) (c : ℝ) : force (fun s=>k (s+c))=fun s=>force k (s+c) := by
  funext s
  simp only [force,deriv_translate]

theorem scalarEquation_negative {k : ℝ→ℝ} {a b : ℝ}
    (h : ScalarEquation k a b) : ScalarEquation (fun s=> -k s) a (-b) := by
  intro s
  have eq:=h s
  dsimp only [numerator,supportDerivative] at eq ⊢
  simp only [force_negative,deriv_negative]
  linear_combination eq

theorem scalarEquation_translate {k : ℝ→ℝ} {a b : ℝ}
    (h : ScalarEquation k a b) (c : ℝ) : ScalarEquation (fun s=>k (s+c)) a b := by
  intro s
  have eq:=h (s+c)
  dsimp only [numerator,supportDerivative] at eq ⊢
  simpa only [force_translate,deriv_translate] using eq

/-- Reflection with an orientation-preserving arclength lift induces
antiperiodic curvature. It also rules out rotation. -/
theorem rotation_zero_of_curvature_antiperiod {k : ℝ→ℝ} {a b c : ℝ}
    (hk : Differentiable ℝ k) (non : ∃s t,k s≠k t)
    (h : ScalarEquation k a b) (anti : ∀s,k (s+c)= -k s) : b=0 := by
  have e : (fun s=> -k (s+c))=k := funext fun s=>by rw [anti,neg_neg]
  have opposite:=scalarEquation_negative (scalarEquation_translate h c)
  change ScalarEquation (fun s=> -k (s+c)) a (-b) at opposite
  rw [e] at opposite
  have nz : ∃s,deriv k s≠0 := by
    by_contra! dz
    obtain ⟨s,t,ne⟩:=non
    exact ne (is_const_of_deriv_eq_zero hk dz s t)
  obtain ⟨s,ns⟩:=nz
  have diff:=scalar_parameter_difference h opposite s
  simp only [sub_self,zero_mul,zero_add] at diff
  have hb:=(mul_eq_zero.mp diff).resolve_right ns
  linarith

theorem no_mirror_phase_of_rotation {k : ℝ→ℝ} {a b : ℝ}
    (hk : Differentiable ℝ k) (non : ∃s t,k s≠k t)
    (h : ScalarEquation k a b) (spin : b≠0) :
    ¬ ((∃c,∀s,k (c-s)=k s) ∨ (∃c,∀s,k (s+c)= -k s)) := by
  rintro (⟨c,hr⟩|⟨c,hr⟩)
  · exact spin (rotation_zero_of_reflection hk non h hr)
  · exact spin (rotation_zero_of_curvature_antiperiod hk non h hr)

#print axioms no_mirror_phase_of_rotation
end ClosedSimilarity.ScalarReconstruction
