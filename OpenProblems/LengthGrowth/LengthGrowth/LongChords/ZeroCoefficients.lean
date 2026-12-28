import LengthGrowth.LongChords.ZeroCapped

/-! # Radial and angular coefficients of the phase loss -/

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

theorem linear_pair (k x y a b u v : ℝ) :
    linear k 0 x y a b*u+linear k 0 y x b a*v=
      tang k (size 0 x y)*(a*u+b*v)+
      bendCoeff k (size 0 x y)*(x*u+y*v)*(x*a+y*b) := by
  rw [linear,linear,swap 0 y x]
  ring

theorem split_pair (k : ℝ) (p : 0<w) (i : x^2+y^2=1)
    (j : a=w^2*(u-2*x*(u*x+v*y))) (h : b=w^2*(v-2*y*(u*x+v*y))) :
    tang k w*(a*u+b*v)+bendCoeff k w*(w*x*u+w*y*v)*(w*x*a+w*y*b)=
    -(w^2)*PhaseLimit.second k w*(u*x+v*y)^2+
      w*PhaseLimit.slope k w*(v*x-u*y)^2 := by
  have q : a*u+b*v=w^2*((v*x-u*y)^2-(u*x+v*y)^2) := by
    rw [j,h]
    linear_combination -(w^2*(u^2+v^2))*i
  have t : w*x*a+w*y*b= -(w^3)*(u*x+v*y) := by
    rw [j,h]
    linear_combination -(2*w^3*(u*x+v*y))*i
  rw [q,t,tang,bendCoeff,tang]
  field_simp
  ring

theorem bend_pair (v : 0<N (P₁ x) (P₂ x)) (p : DifferentiableAt ℝ P₁ x)
    (q : DifferentiableAt ℝ P₂ x) (k) :
    bend k 0 P₁ P₂ x*deriv P₁ x+bend k 0 P₂ P₁ x*deriv P₂ x=
    let w := (Planar.rad P₁ P₂ x)⁻¹;
    -(w^2)*PhaseLimit.second k w*alongW P₁ P₂ x^2+
      w*PhaseLimit.slope k w*acrossW P₁ P₂ x^2 := by
  rw [Fiber.bend,Fiber.bend,linear_pair,polar_size v,polar_value P₁ P₂,flip_polar P₁ P₂,
    deriv_polar v p q,deriv_flip v p q,along_eq,across_eq]
  exact split_pair k (inv_pos.mpr (rad_pos v)) (unit_eq v) rfl rfl

theorem exact_minus (h : 0<size 0 x y) (k) :
    minus k 0 x y=PhaseLimit.cap k (size 0 x y)-size 0 x y*PhaseLimit.slope k (size 0 x y) := by
  have t : size 0 x y^2=x^2+y^2 := by rw [size_sq];ring
  unfold minus plus phi grad
  rw [swap 0 y x]
  field_simp
  linear_combination (PhaseLimit.slope k (size 0 x y))*t

end Cap

end

/-! ## The two nonnegative coefficients of the phase loss -/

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

def gapCost (k w a b : ℝ) := 3/2*k^2*(PhaseLimit.cap k w)^3*a^2+
  3*k*(PhaseLimit.cap k w)^2*b^2

def dissDensity (k m : ℝ) (P₁ P₂ : ℝ → ℝ) (x : ℝ) :=
  (1/density m (amplitude P₁ P₂) x)*
    gapCost k (Planar.rad P₁ P₂ x)⁻¹ (alongW P₁ P₂ x) (acrossW P₁ P₂ x)

theorem split_cost (l : 0<k) (p : 0<w) (a b : ℝ) :
    (PhaseLimit.cap k w-w*PhaseLimit.slope k w)*(3/2*a^2+3*b^2)-
      3*(-(w^2)*PhaseLimit.second k w*a^2+w*PhaseLimit.slope k w*b^2)=gapCost k w a b := by
  obtain ⟨i,j⟩ := cap_coefficients l.le p
  unfold gapCost
  linear_combination -(3/2*a^2)*i - (3*b^2)*j

theorem gap_formula (l : 0<k) (v : 0<N (P₁ x) (P₂ x)) (p : DifferentiableAt ℝ P₁ x)
    (q : DifferentiableAt ℝ P₂ x) (m) :
    minus k 0 (polar P₁ P₂ x) (polar P₂ P₁ x)*cost m P₁ P₂ x+
      3*mean/m*(recoiling k 0 P₁ P₂ x+recoiling k 0 P₂ P₁ x)=dissDensity k m P₁ P₂ x := by
  have y := inv_pos.mpr (rad_pos v)
  have h := bend_pair v p q k
  have t : 1/density m (amplitude P₁ P₂) x=mean*Planar.rad P₁ P₂ x/m := by
    rw [density,amp_sq,one_div,inv_div]
  have w : cost m P₁ P₂ x = mean*Planar.rad P₁ P₂ x/m*
      (3/2*alongW P₁ P₂ x^2+3*acrossW P₁ P₂ x^2) := by
    rw [←t];rfl
  rw [exact_minus ((inv_pos.mpr (rad_pos v)).trans_le (smoothed_size v 0)),polar_size v,
    w,recoiling,recoiling,direction,direction,flipRad P₂ P₁,dissDensity,t,←split_cost l y]
  linear_combination -(3*mean/m*Planar.rad P₁ P₂ x)*h

end Cap

end

/-! ## Identification with the geometric integrand in the paper -/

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

theorem polar_derivatives (v : 0<N (P₁ x) (P₂ x)) (p : DifferentiableAt ℝ P₁ x)
    (q : DifferentiableAt ℝ P₂ x) :
    deriv (Planar.rad P₁ P₂) x=alongW P₁ P₂ x ∧
    Planar.rad P₁ P₂ x^2*((deriv (Dissipation.Gradient.dir1 P₁ P₂) x)^2+
      (deriv (Dissipation.Gradient.dir2 P₁ P₂) x)^2)=acrossW P₁ P₂ x^2 := by
  have h : HasDerivAt (Planar.rad P₁ P₂) (alongW P₁ P₂ x) x := by
    apply (((p.hasDerivAt.pow 2).add (q.hasDerivAt.pow 2)).sqrt v.ne').congr_deriv
    rw [along_eq]
    simp only [Planar.rad,Phase.Time.radius,Pi.add_apply,Pi.pow_apply,Nat.cast_ofNat,
      Nat.reduceSub,pow_one]
    ring
  refine ⟨h.deriv,?_⟩
  have r := rad_pos v
  have y : deriv (Dissipation.Gradient.dir1 P₁ P₂) x =
    (deriv P₁ x*Planar.rad P₁ P₂ x-P₁ x*alongW P₁ P₂ x)/Planar.rad P₁ P₂ x^2 :=
    (p.hasDerivAt.div h r.ne').deriv
  have z : deriv (Dissipation.Gradient.dir2 P₁ P₂) x =
    (deriv P₂ x*Planar.rad P₁ P₂ x-P₂ x*alongW P₁ P₂ x)/Planar.rad P₁ P₂ x^2 :=
    (q.hasDerivAt.div h r.ne').deriv
  rw [y,z,along_eq,across_eq]
  exact Dissipation.Gradient.polar_algebra r (rad_sq ..)

theorem geometric (v : 0<N (P₁ x) (P₂ x)) (p : DifferentiableAt ℝ P₁ x)
    (q : DifferentiableAt ℝ P₂ x) (k m) :
    dissDensity k m P₁ P₂ x=
      let S := Planar.rad P₁ P₂ x
      let G := PhaseLimit.cap k (1/S)
      let Y := deriv (Dissipation.Gradient.dir1 P₁ P₂) x^2+
        deriv (Dissipation.Gradient.dir2 P₁ P₂) x^2
      1/(m/(mean*S))*(3/2*k^2*G^3*deriv (Planar.rad P₁ P₂) x^2+3*k*G^2*S^2*Y) := by
  dsimp only
  obtain ⟨h,j⟩ := polar_derivatives v p q
  rw [dissDensity,gapCost,density,amp_sq,h,←j,one_div (Planar.rad P₁ P₂ x)]
  ring

end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.bend_pair
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.exact_minus
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.gap_formula
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.geometric
