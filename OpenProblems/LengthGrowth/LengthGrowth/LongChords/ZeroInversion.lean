import LengthGrowth.LongChords.ZeroSmoothed

/-! # Uniform bounds from the differential of inversion -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

variable {X Y : ℕ → ℝ → ℝ → ℝ} {j₁ : ℕ → ℕ} {σ ξ₀ : ℕ → ℝ}

variable {X₀ Y₀ : ℕ → ℝ → ℝ}

open Equation

variable {A₁ A₂ : ℝ → ℝ} {α : ℝ}

open Fiber

open Oscillation Oscillation.Rotor

open Dissipation.Gradient (squareCost)

def alongW (P₁ P₂ : ℝ → ℝ) :=
  parallelPart (amplitude P₁ P₂) P₁ P₂ (deriv P₁) (deriv P₂)
def acrossW (P₁ P₂ : ℝ → ℝ) :=
  transversePart (amplitude P₁ P₂) P₁ P₂ (deriv P₁) (deriv P₂)

theorem along_eq (P₁ P₂ x) : alongW P₁ P₂ x =
    deriv P₁ x*(P₁ x/Planar.rad P₁ P₂ x)+deriv P₂ x*(P₂ x/Planar.rad P₁ P₂ x) := by
  rw [alongW,parallelPart,amp_sq]

theorem across_eq (P₁ P₂ x) : acrossW P₁ P₂ x =
    deriv P₂ x*(P₁ x/Planar.rad P₁ P₂ x)-deriv P₁ x*(P₂ x/Planar.rad P₁ P₂ x) := by
  rw [acrossW,transversePart,amp_sq]

theorem unit_eq (v : 0<N (P₁ x) (P₂ x)) :
    (P₁ x/Planar.rad P₁ P₂ x)^2+(P₂ x/Planar.rad P₁ P₂ x)^2=1 := by
  simpa only [amp_sq] using amp_unit v

theorem polar_value (P₁ P₂ x) :
    polar P₁ P₂ x=(Planar.rad P₁ P₂ x)⁻¹*(P₁ x/Planar.rad P₁ P₂ x) := by
  rw [polar,invX,←rad_sq];ring

theorem flip_polar (P₁ P₂ x) :
    polar P₂ P₁ x=(Planar.rad P₁ P₂ x)⁻¹*(P₂ x/Planar.rad P₁ P₂ x) := by
  rw [polar_value,flipRad]

theorem polar_size (v : 0<N (P₁ x) (P₂ x)) :
    size 0 (polar P₁ P₂ x) (polar P₂ P₁ x)=(Planar.rad P₁ P₂ x)⁻¹ := by
  rw [size,polar_value P₁ P₂,flip_polar P₁ P₂,mul_pow,mul_pow,
    ←mul_add,unit_eq v,mul_one,zero_pow (by decide : 2≠0),add_zero]
  exact Real.sqrt_sq (inv_nonneg.mpr (rad_nn ..))

theorem deriv_polar (v : 0<N (P₁ x) (P₂ x)) (p : DifferentiableAt ℝ P₁ x)
    (q : DifferentiableAt ℝ P₂ x) :
    deriv (polar P₁ P₂) x = (Planar.rad P₁ P₂ x)⁻¹^2*
      (deriv P₁ x-2*(P₁ x/Planar.rad P₁ P₂ x)*alongW P₁ P₂ x) := by
  have d := p.hasDerivAt.div ((p.hasDerivAt.pow 2).add (q.hasDerivAt.pow 2)) v.ne'
  have r : deriv (polar P₁ P₂) x=(deriv P₁ x*N (P₁ x) (P₂ x)-
      P₁ x*(2*P₁ x*deriv P₁ x+2*P₂ x*deriv P₂ x))/(N (P₁ x) (P₂ x))^2 := by
    simpa only [Pi.add_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] using! d.deriv
  have h := rad_pos v
  rw [r,←rad_sq,along_eq]
  field_simp

theorem deriv_flip (v : 0<N (P₁ x) (P₂ x)) (p : DifferentiableAt ℝ P₁ x)
    (q : DifferentiableAt ℝ P₂ x) :
    deriv (polar P₂ P₁) x = (Planar.rad P₁ P₂ x)⁻¹^2*
      (deriv P₂ x-2*(P₂ x/Planar.rad P₁ P₂ x)*alongW P₁ P₂ x) := by
  rw [deriv_polar (by rw [flipN];exact v) q p,along_eq,along_eq,flipRad P₂ P₁,add_comm]

end Cap

end

/-! ## Uniform derivative control as the smoothing is removed -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

variable {X Y : ℕ → ℝ → ℝ → ℝ} {j₁ : ℕ → ℕ} {σ ξ₀ : ℕ → ℝ}

variable {X₀ Y₀ : ℕ → ℝ → ℝ}

open Equation

variable {A₁ A₂ : ℝ → ℝ} {α : ℝ}

open Fiber

open Oscillation Oscillation.Rotor

open Dissipation.Gradient (squareCost)

theorem reflected (v : 0<N (P₁ x) (P₂ x)) (p : DifferentiableAt ℝ P₁ x)
    (q : DifferentiableAt ℝ P₂ x) :
    gradient (polar P₁ P₂) (polar P₂ P₁) x=
      ((Planar.rad P₁ P₂ x)⁻¹^2)^2*gradient P₁ P₂ x := by
  rw [gradient,gradient,deriv_polar v p q,deriv_flip v p q,N,N,mul_pow,mul_pow,←mul_add]
  congr 1
  rw [along_eq]
  linear_combination 4*(deriv P₁ x*(P₁ x/Planar.rad P₁ P₂ x)+deriv P₂ x*(P₂ x/Planar.rad P₁ P₂ x))^2*
    (unit_eq v)

theorem pol_bound (v : 0<N (P₁ x) (P₂ x)) (p : DifferentiableAt ℝ P₁ x)
    (q : DifferentiableAt ℝ P₂ x) :
    |deriv (polar P₁ P₂) x|+|deriv (polar P₂ P₁) x|≤
      2*((Planar.rad P₁ P₂ x)⁻¹^2*√(gradient P₁ P₂ x)) := by
  have y : √(gradient (polar P₁ P₂) (polar P₂ P₁) x)=(Planar.rad P₁ P₂ x)⁻¹^2*√(gradient P₁ P₂ x) := by
    rw [reflected v p q,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]
  rw [two_mul,←y]
  exact add_le_add (coord ..) (coord' ..)

theorem smoothed_size (v : 0<N (P₁ x) (P₂ x)) (d) :
    (Planar.rad P₁ P₂ x)⁻¹≤size d (polar P₁ P₂ x) (polar P₂ P₁ x) := by
  rw [←polar_size v,size,size]
  apply Real.sqrt_le_sqrt
  rw [zero_pow (by decide : 2≠0),add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem bend_est (l : 0<k) (v : 0<N (P₁ x) (P₂ x)) (p : DifferentiableAt ℝ P₁ x)
    (q : DifferentiableAt ℝ P₂ x) (d : ℝ) :
    |bend k d P₁ P₂ x|≤6/k*√(gradient P₁ P₂ x) := by
  have h := inv_pos.mpr (rad_pos v)
  have u := smoothed_size v d
  apply (linear_est l (h.trans_le u) _ _).trans
  refine le_trans (mul_le_mul (div_le_div_of_nonneg_left (by positivity)
    (sq_pos_of_pos h) (pow_le_pow_left₀ h.le u 2)) (pol_bound v p q) (by positivity)
    (by positivity)) ?_
  apply le_of_eq
  have h₁ := rad_pos v
  field_simp
  ring

end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.polar_size
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.deriv_polar
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.reflected
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.bend_est
