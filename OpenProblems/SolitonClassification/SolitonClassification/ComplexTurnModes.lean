import SolitonClassification.ComplexStressRadiusBounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Complex Set
namespace ClosedSimilarity.ComplexStress

/-- The complex tangent in one of the two isotropic directions. -/
def tangentFactor (j : ℂ) (θ : ℂ → ℂ) (z : ℂ) : ℂ := exp (j * θ z)

def stressMode (j : ℂ) (Y : ℂ → State) (z : ℂ) : ℂ := Y z 2 + j * Y z 3

def curvatureMode (j : ℂ) (Y : ℂ → State) (z : ℂ) : ℂ := Y z 1 + j * (Y z 0)^2 / 2

theorem factor_mul_opposite (j : ℂ) (θ : ℂ → ℂ) (z : ℂ) :
    tangentFactor j θ z * tangentFactor (-j) θ z = 1 := by
  simp [tangentFactor, ← Complex.exp_add]

/-- Identities for the two integrating factors, in the actual four stress
coordinates and with arbitrary complex similarity parameters. -/
theorem turn_mode_derivatives {a b j z : ℂ} {Y : ℂ → State} {θ : ℂ → ℂ}
    (hj : j^2 = -1) (dy : HasDerivAt Y (field a b (Y z)) z)
    (dt : HasDerivAt θ (Y z 0) z) :
    HasDerivAt (fun w => tangentFactor j θ w * stressMode j Y w)
      (tangentFactor j θ z * (-b + j*a)) z ∧
    HasDerivAt (fun w => tangentFactor (-j) θ w * curvatureMode j Y w)
      (tangentFactor (-j) θ z * Y z 2) z := by
  have dk := hasDerivAt_pi.mp dy (0 : Fin 4)
  have dv := hasDerivAt_pi.mp dy (1 : Fin 4)
  have df := hasDerivAt_pi.mp dy (2 : Fin 4)
  have dh := hasDerivAt_pi.mp dy (3 : Fin 4)
  have tf (q : ℂ) : HasDerivAt (tangentFactor q θ)
      (tangentFactor q θ z * (q * Y z 0)) z := (dt.const_mul q).cexp
  constructor
  · apply ((tf j).mul (df.add (dh.const_mul j))).congr_deriv
    dsimp
    linear_combination (tangentFactor j θ z * Y z 0 * Y z 3) * hj
  · apply ((tf (-j)).mul (dv.add (((dk.pow 2).const_mul j).div_const 2))).congr_deriv
    dsimp
    linear_combination -(tangentFactor (-j) θ z * (Y z 0)^3 / 2) * hj

/-- Uniform boundedness on a set, including sets with a missing endpoint. -/
def NormBoundOn (f : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀z ∈ S, ‖f z‖ ≤ B

theorem NormBoundOn.mul {f g : ℂ → ℂ} {S : Set ℂ} (hf : NormBoundOn f S)
    (hg : NormBoundOn g S) : NormBoundOn (fun z => f z * g z) S := by
  obtain ⟨A,ha,hf⟩ := hf
  obtain ⟨B,hb,hg⟩ := hg
  exact ⟨A*B,mul_nonneg ha hb,fun z hz => by
    rw [norm_mul]
    exact mul_le_mul (hf z hz) (hg z hz) (norm_nonneg _) ha⟩

theorem NormBoundOn.add {f g : ℂ → ℂ} {S : Set ℂ} (hf : NormBoundOn f S)
    (hg : NormBoundOn g S) : NormBoundOn (fun z => f z + g z) S := by
  obtain ⟨A,ha,hf⟩ := hf
  obtain ⟨B,hb,hg⟩ := hg
  exact ⟨A+B,add_nonneg ha hb,fun z hz =>
    (norm_add_le _ _).trans (add_le_add (hf z hz) (hg z hz))⟩

theorem normBoundOn_const (c : ℂ) (S : Set ℂ) : NormBoundOn (fun _ => c) S :=
  ⟨‖c‖,norm_nonneg _,fun _ _ => le_rfl⟩

theorem NormBoundOn.of_eqOn {f g : ℂ → ℂ} {S : Set ℂ} (hf : NormBoundOn f S)
    (h : EqOn g f S) : NormBoundOn g S := by
  obtain ⟨A,ha,cap⟩:=hf
  exact ⟨A,ha,fun z hz => h hz ▸ cap z hz⟩

theorem normBoundOn_of_derivative {f g : ℂ → ℂ} {S : Set ℂ} {c : ℂ} {D : ℝ}
    (cv : Convex ℝ S) (hc : c ∈ S) (hD : ∀z ∈ S, ‖z-c‖ ≤ D)
    (df : ∀z ∈ S, HasDerivAt f (g z) z) (hg : NormBoundOn g S) : NormBoundOn f S := by
  obtain ⟨A,ha,cap⟩:=hg
  have dp := (norm_nonneg _).trans (hD c hc)
  refine ⟨‖f c‖ + A*D,by positivity,fun z hz => ?_⟩
  have step:=cv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (df w hw).hasDerivWithinAt) cap hc hz
  calc ‖f z‖ = ‖(f z - f c) + f c‖ := by rw [sub_add_cancel]
       _ ≤ ‖f z - f c‖ + ‖f c‖ := norm_add_le _ _
       _ ≤ _ := by linarith [step, mul_le_mul_of_nonneg_left (hD z hz) ha]

end ClosedSimilarity.ComplexStress
#print axioms ClosedSimilarity.ComplexStress.turn_mode_derivatives
