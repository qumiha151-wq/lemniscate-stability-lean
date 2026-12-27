import LengthGrowth.LongChords.StressPatching

/-! # Oriented stress coordinates for the translation modes -/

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

variable {S w : ℝ} {η : ℂ}
open Oscillation.Rotor

def direction (η : ℂ) (h : ‖η‖=1) : Projection where
  L := Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) (conj η))
  bd := by
    intro z
    change |(conj η*z).re|≤‖z‖
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,Complex.norm_conj,h,one_mul]

theorem decompose {v : ℂ} (n : ‖v‖=1) (h : η=x • v+w • (I*v)) :
    (conj η)*v=(x:ℂ)-w*I := by
  have p : v*conj v=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,n];norm_num
  rw [h]
  simp only [Complex.real_smul,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  linear_combination ((x:ℂ)-w*I)*p

theorem fiber_coords {z : Mark} (n : ‖axis z‖=1) (s : 0<S) (u : ‖η‖=1)
    (p : forceVector z=S • η) (i : S*x=z.1^2/2) (j : S*w=z.2.1) :
    angleAt (direction η u) z=(x,w) ∧ x^2+w^2=1 ∧
    axis z=x • η - w • (I*η) ∧ side z=w • η + x • (I*η) := by
  have h : η=x • axis z+w • (I*axis z) := by
    suffices S • η=S • (x • axis z+w • (I*axis z)) from by
      simpa only [inv_smul_smul₀ s.ne'] using congrArg (fun y : ℂ => S⁻¹ • y) this
    rw [smul_add,smul_smul,smul_smul,i,j,←p]
    rfl
  have d := decompose n h
  have f := congrArg (fun v : ℂ => ‖v‖^2) d
  simp only [norm_mul,Complex.norm_conj,u,n,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im] at f
  have l : x^2+w^2=1 := by linarith only [f]
  have k : axis z=x • η - w • (I*η) := by
    simp only [Complex.real_smul]
    have b : η*conj η=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,u];norm_num
    linear_combination η*d - axis z*b
  refine ⟨?_,l,k,?_⟩
  · change ((conj η*axis z).re,(conj η*(I*axis z)).re)=(x,w)
    rw [mul_left_comm (conj η) I,d]
    simp
  change I*axis z=_
  rw [k]
  simp only [Complex.real_smul]
  linear_combination -((w:ℂ)*η)*Complex.I_sq
end ForceTest
end Label
end Material
end Recovery

end

/-! ## Rotating and normalizing the translation defect -/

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

def transfer (z : Mark) : ℂ :=
  (3*(z.1^2/2)) • side z + (2*z.2.1) • axis z - (3*mean*‖forceVector z‖) • side z
def defect (J : Projection) (z : Mark) := J.L (transfer z)
theorem defect_ct (J) : Continuous (defect J) := by
  apply J.L.continuous.comp (f:=transfer)
  have p := force_ct.norm
  unfold transfer side axis
  fun_prop

theorem rotated (J : Projection) (a : axis z=x • η - w • (I*η)) (b : side z=w • η + x • (I*η))
    (i : S*x=z.1^2/2) (j : S*w=z.2.1) (h : x^2+w^2=1) (l : ‖forceVector z‖=S) :
    defect J z =
      S*J.L η*(5*x*w-3*mean*w) + S*J.L (I*η)*(5*x^2-2-3*mean*x) := by
  simp only [defect,transfer,←i,←j,a,b,l,map_smul,map_add,map_sub,smul_eq_mul]
  linear_combination (-2*S*J.L (I*η))*h

def approx (J : Projection) (η : ℂ) (u : ‖η‖=1) (S : ℝ) (f₁ f₂ : Jet) (z : Mark) : ℝ :=
  J.L η/(2*S)*cubicSymbol (direction η u) f₁ z +
  J.L (I*η)/(2*S)*cubicSymbol (direction η u) f₂ z

theorem approx_ct (J η u S f₁ f₂) : Continuous (approx J η u S f₁ f₂) :=
  (continuous_const.mul (symbol_ct _ _)).add (continuous_const.mul (symbol_ct _ _))

theorem approx_vanish (u₁ : Batch ps c C) (J η u S f₁ f₂) :
    Vanish u₁ (approx J η u S f₁ f₂) :=
  Vanish.add (continuous_const.mul (symbol_ct _ _)) (continuous_const.mul (symbol_ct _ _))
    ((angular u₁ _ _).mul _) ((angular u₁ _ _).mul _)

theorem reduce (J : Projection) (u : ‖η‖=1) (s : 0<S) (f₁ f₂ : Jet)
    (a : angleAt (direction η u) z=(x,w))
    (i : S*x=z.1^2/2) (j : S*w=z.2.1) (h : x^2+w^2=1) :
    approx J η u S f₁ f₂ z =
      S*J.L η*f₁.coeff x w (x,w) + S*J.L (I*η)*f₂.coeff x w (x,w) := by
  simp only [approx,cubicSymbol,a,Cubic.normalized x w S _ (x,w) i j h]
  field_simp
end ForceTest
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.decompose
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.fiber_coords
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.defect_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.rotated
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.approx_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.approx_vanish
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.reduce
