import LengthGrowth.LongChords.OrientedFrame

/-! # Weak translation projection for actual material curves -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

open Oscillation.Rotor.Moments Testing Geometry
namespace ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Batch ps c C}
  {B : ℝ}

variable {A D₀ : Mark → ℝ} {φ ψ : ℝ → ℝ}

variable {o : ℂ}

variable {S w : ℝ} {η : ℂ} {z : Mark}
open Oscillation.Rotor

theorem fixed_stress (u₁ : Batch ps c C) (J : Projection) (o : ℂ)
    (h : o∈forceVector '' box c M) (e : 0<ε) :
    ∃ D₀ : Mark → ℝ,Continuous D₀ ∧ Vanish u₁ D₀ ∧
      ∀ z∈box c M,forceVector z=o → |defect J z-D₀ z|<ε := by
  let S := ‖o‖
  let η := S⁻¹ • o
  have s : 0<S := by
    obtain ⟨z,p,rfl⟩ := h
    exact (u₁.annulus 0).pos.trans_le p.2.2.2.1
  have u : ‖η‖=1 := by
    rw [show η=S⁻¹ • o from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_mul_cancel₀ s.ne'
  have l : ‖I*η‖=1 := by rw [norm_mul,Complex.norm_I,u,one_mul]
  let δ := ε/(2*S+1)
  have d : 0<δ := by unfold δ;positivity
  obtain ⟨f₁,f₂,k⟩ := translation d
  refine ⟨_,approx_ct J η u S f₁ f₂,approx_vanish u₁ _ _ _ _ _ _,?_⟩
  intro z m y
  let x := (z.1^2/2)/S
  let w := z.2.1/S
  have i : S*x=z.1^2/2 := mul_div_cancel₀ _ s.ne'
  have j : S*w=z.2.1 := mul_div_cancel₀ _ s.ne'
  have a : forceVector z=S • η := y.trans (smul_inv_smul₀ s.ne' _).symm
  obtain ⟨b,g,r,t⟩ := fiber_coords m.2.2.1 s u a i j
  obtain ⟨f,h₀⟩ := k x w (by unfold x;positivity) g
  have bound₀ {y : ℂ} {a b : ℝ} (n : ‖y‖=1) (r : |a-b|≤δ) :
      |S*J.L y*(a-b)|≤S*δ := by
    rw [abs_mul,abs_mul,abs_of_pos s]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left ((J.bd y).trans_eq n) s.le).trans_eq
      (mul_one S)) r (abs_nonneg _) s.le
  rw [rotated J r t i j g (by rw [y]),reduce J u s f₁ f₂ b i j g,
    add_sub_add_comm,←mul_sub,←mul_sub]
  apply (abs_add_le _ _).trans_lt
  apply (add_le_add (bound₀ u f) (bound₀ l h₀)).trans_lt
  have j₀ : (2*S+1)*δ=ε := mul_div_cancel₀ _ (by positivity)
  linarith only [j₀,d]

theorem translation_projection (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (J : Projection) :
    Vanish u₁ (defect J) :=
  glue v₁ (defect_ct J) (fun o h _ e => fixed_stress u₁ J o h e)
end ForceTest
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.fixed_stress
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.translation_projection
