import LengthGrowth.ActualFlow.TailSplit

noncomputable section
namespace LengthGrowth.RotatingFront.Tail

theorem root (w : ℝ) (hw : 11/100 ≤ w) (hw' : w ≤ 12/100) :
    ∃ a : ℝ, 28/100 ≤ a ∧ a ≤ 31/100 ∧
      16*a^2*((5/4+2*a^2)^2-2) = w^2 := by
  let f (a : ℝ) := 16*a^2*((5/4+2*a^2)^2-2)
  have hc : Continuous f := by unfold f; fun_prop
  have h₁ : f (28/100) ≤ w^2 := by
    unfold f
    exact le_trans (by norm_num : (16:ℝ)*(28/100)^2*((5/4+2*(28/100)^2)^2-2) ≤ 0)
        (sq_nonneg _)
  have h₂ : w^2 ≤ f (31/100) := by
    have h : w^2 ≤ (12/100:ℝ)^2 := by nlinarith
    exact h.trans (by norm_num [f])
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (f := f)
    (by norm_num : (28/100:ℝ) ≤ 31/100) hc.continuousOn (show w^2 ∈ Set.Icc _ _ from ⟨h₁,h₂⟩)
  exact ⟨a,ha.1,ha.2,he⟩

/-- A real two-plane construction of the dichotomy for the explicit
linearization. The boundary matrix has the kernel of the stable graph. -/
theorem spectral (w : ℝ) (hw : 11/100 ≤ w) (hw' : w ≤ 12/100) :
    ∃ a v : ℝ, 28/100 ≤ a ∧ a ≤ 31/100 ∧
      16*a^2*((5/4+2*a^2)^2-2) = w^2 ∧
      v = 5/4+2*a^2-w/(4*a) ∧ ‖boundary w a v‖ ≤ 4 ∧
      ∃ d : LinearData V4, d.A = linear w ∧
        ∀ x, boundary w a v x = 0 → d.S x = x := by
  obtain ⟨a,ha,ha',he⟩ := root w hw hw'
  have h1 : 0 < a := by linarith
  have h2 : |a| ≤ 1/3 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h3 : |w| ≤ 12/100 := abs_le.mpr ⟨by linarith,hw'⟩
  have h4 : 0 ≤ w/(4*a) := div_nonneg (by linarith) (by positivity)
  have h5 : w/(4*a) ≤ 11/100 := (div_le_iff₀ (by positivity : 0 < 4*a)).mpr
      (by linarith)
  let v := 5/4+2*a^2-w/(4*a)
  let r := 5/4+2*a^2+w/(4*a)
  have h6 : 6/5 ≤ v := by unfold v; nlinarith only [ha,h5]
  have h7 : v ≤ 8/5 := by unfold v; nlinarith only [h1,ha',h4]
  have h8 : 6/5 ≤ r := by unfold r; nlinarith only [h4,sq_nonneg a]
  have h9 : r ≤ 8/5 := by unfold r; nlinarith only [h1,ha',h5]
  have hp : v*r = 2 := by
    apply mul_left_cancel₀ (show 16*a^2 ≠ 0 by positivity)
    calc
      _ = 16*a^2*(5/4+2*a^2)^2-w^2 := by unfold v r; field_simp; ring
      _ = _ := by linarith only [he]
  have hf : 2*a*(r-v)=w := by unfold r v; field_simp; ring
  let d : Block := ⟨w,a,v,r,h3,h2,h6,h7,h8,h9,by unfold v r; ring,hp,hf⟩
  have hi : 1/4 ≤ d.a := show 1/4 ≤ a by linarith
  exact ⟨a,v,ha,ha',he,rfl,boundary_bound h3 h2 (by linarith) h7,
     d.linearData hi,rfl,d.stable_of_zero hi⟩

end LengthGrowth.RotatingFront.Tail
#print axioms LengthGrowth.RotatingFront.Tail.spectral
