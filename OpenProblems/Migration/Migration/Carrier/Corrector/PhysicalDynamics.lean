import Migration.Carrier.Corrector.UniformCorrection

/-! # Exact free and length-penalized normal laws for the corrected curve -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Corrector

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

variable {α : Site → ℝ}

open Modulation Reconstruction Release
variable {κ t x ξ : ℝ} {X : ℝ → ℝ → ℂ} {γ : ℝ → ℂ}

def lengthVector (κ : ℝ) (γ : ℝ → ℂ) (x : ℝ) :=
  (κ:ℂ)*(reciprocalSquare (deriv γ x)*deriv (deriv γ) x)

theorem length_normal (k : ContDiff ℝ 4 γ) (s : deriv γ x ≠ 0) (κ : ℝ) :
    Inner.inner ℝ (Flow.normal γ x) (lengthVector κ γ x) = κ * Flow.curvature γ x := by
  have d : ContDiff ℝ 3 (deriv γ) := Fourth.lower k
  rw [← normal_ratio s,lengthVector,reciprocalSquare_eq,
    Modulation.curvature (d.differentiable (by decide) x) s,logSlope,Flow.speed,
    mul_div_assoc,mul_div_assoc]
  have u := norm_ne_zero_iff.mpr s
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
  field_simp

theorem penalty_normal (d : ContDiff ℝ 4 (X t)) (s : deriv (X t) x ≠ 0)
    (g κ : ℝ) (e : Comparison.residual g (raw X t x) - lengthVector κ (X t) x = 0) :
    normalDefect X t x = κ*Flow.curvature (X t) x := by
  rw [← residual_normal d s g,sub_eq_zero.mp e,length_normal d s]

end

/-! ## Interpreting the vector residual on a measured cylinder -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

variable {α : Site → ℝ}

open Modulation Reconstruction Release
variable {κ t x ξ : ℝ} {X : ℝ → ℝ → ℂ} {γ : ℝ → ℂ}

variable {G : Cylinder a b → ℝ}
def base (X : ℝ → ℝ → ℂ) (G : Cylinder a b → ℝ) : BaseJet a b :=
  ⟨fun p => deriv (X p.1) p.2,
    fun p => deriv (deriv (X p.1)) p.2,
    fun p => deriv (deriv (deriv (X p.1))) p.2,
    fun p => deriv (deriv (deriv (deriv (X p.1)))) p.2,
    fun p => G p,0⟩

def velocity (X : ℝ → ℝ → ℂ) : Wiener.Field a b :=
  fun p => dt X p.1 p.2

def deform (l : a ≤ b) (X : ℝ → ℝ → ℂ) (u : Wiener.Field a b) (t : ℝ) :=
  X t + atTime l u t

theorem measurement (p : Cylinder a b) (n : deriv (X p.1) p.2 ≠ 0) (κ : ℝ) :
    original (velocity X) (penalize (base X G) κ) p =
      Comparison.residual (G p) (Comparison.raw X p.1 p.2) - lengthVector κ (X p.1) p.2 := by
  simp only [Comparison.raw,residual_eq _ n,original,velocity,penalize,base,coeff,lower,
    Arguments.lowPart,probes,arg,Pi.add_apply,lengthVector,Pi.mul_apply]
  abel

theorem measured_free (p : Cylinder a b) (n : deriv (X p.1) p.2 ≠ 0) :
    original (velocity X) (base X G) p =
      Comparison.residual (G p) (Comparison.raw X p.1 p.2) := by
  have e := measurement (G:=G) p n 0
  rw [lengthVector,Complex.ofReal_zero,zero_mul,sub_zero] at e
  exact e

theorem at_slice (l : a ≤ b) (u : Wiener.Field a b) (τ : Icc a b) :
    atTime l u τ = Terminal.slice u τ := funext fun _ => atTime_eq l u τ _

theorem deform_slice (l : a ≤ b) (X : ℝ → ℝ → ℂ) (u : Wiener.Field a b) (τ : Icc a b) :
    deform l X u τ = X τ + Terminal.slice u τ := by rw [deform,at_slice]

theorem deform_regular (o : Classical 4 u) (τ : Icc a b)
    (d : ContDiff ℝ 4 (X τ)) : ContDiff ℝ 4 (deform l X u τ) := by
  rw [deform_slice]
  exact d.add (o τ)

end

/-! ## Exact jet reconstruction for the corrected motion -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

variable {α : Site → ℝ}

open Modulation Reconstruction Release
variable {κ t x ξ : ℝ} {X : ℝ → ℝ → ℂ} {γ : ℝ → ℂ}

variable {G : Cylinder a b → ℝ}

variable (d : ∀ t ∈ Icc a b, ContDiff ℝ 4 (X t))
  (p : Correction l N j (penalize (base X G) κ) (velocity X) u M)

theorem point_derivs (u : Wiener.Field a b) (p : Cylinder a b) :
    offsetEntry (Terminal.slice u p.1) p.2 =
      (jet 1 u p,jet 2 u p,jet 3 u p,jet 4 u p,0) := by
  norm_num [Damped.jet,offsetEntry,iteratedDeriv_succ]

include d
theorem deform_data (l : a ≤ b) (s : Classical 4 u) :
    penalize (base (deform l X u) G) κ = update (penalize (base X G) κ) u := by
  have e (p : Cylinder a b) := fourth_add (X:=X) (d p.1 p.1.property) (s p.1) p.2
  simp only [point_derivs,Comparison.raw,Prod.mk_add_mk,add_zero] at e
  simp only [Prod.mk.injEq] at e
  unfold penalize base update
  simp only [show ∀ p : Cylinder a b, deform l X u p.1 = _ from
    fun p => deform_slice l X u p.1]
  congr 1
  · exact funext fun p => (e p).1
  · exact funext fun p => (e p).2.1
  · exact funext fun p => (e p).2.2.1
  exact funext fun p => (e p).2.2.2.1

include p
theorem Correction.nonzero (τ : Icc a b) (x : ℝ) :
    deriv (deform l X u τ) x ≠ 0 := by
  have w := p.positive (τ,x)
  rw [← deform_data d l p.regular] at w
  exact w

end

/-! ## Pointwise dynamics for the physical motion on the interior -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

variable {α : Site → ℝ}

open Modulation Reconstruction Release
variable {κ t x ξ : ℝ} {X : ℝ → ℝ → ℂ} {γ : ℝ → ℂ}

variable {G : Cylinder a b → ℝ}

variable (d : ∀ t ∈ Icc a b, ContDiff ℝ 4 (X t))
  (p : Correction l N j (penalize (base X G) κ) (velocity X) u M)

variable (m : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun s => X s x) t)

include p m
theorem Correction.time (τ : Icc a b) (i : (τ:ℝ) ∈ Ioo a b) (x : ℝ) :
    HasDerivAt (fun s => deform l X u s x)
      (dt X τ x-original (velocity X) (update (penalize (base X G) κ) u) (τ,x)) (τ:ℝ) := by
  have c := p.equation _ i x
  rw [atTime_eq,Pi.neg_apply] at c
  rw [sub_eq_add_neg]
  exact ((m τ i x).hasDerivAt.add c)

include d
theorem Correction.exact (τ : Icc a b) (i : (τ:ℝ) ∈ Ioo a b) (x : ℝ) :
    original (velocity (deform l X u)) (penalize (base (deform l X u) G) κ) (τ,x) = 0 := by
  have h : velocity (deform l X u) (τ,x) =
      velocity X (τ,x)-original (velocity X) (update (penalize (base X G) κ) u) (τ,x) :=
    (p.time m τ i x).deriv
  rw [deform_data d l p.regular]
  simp only [original,Pi.add_apply] at h ⊢
  rw [h]
  abel

theorem Correction.normal (t : ℝ) (i : t ∈ Ioo a b) (x : ℝ) :
    normalDefect (deform l X u) t x = κ*Flow.curvature (deform l X u t) x := by
  let τ : Icc a b := ⟨t,Ioo_subset_Icc_self i⟩
  have z := p.nonzero d τ x
  have e := p.exact d m τ i x
  rw [measurement (τ,x) z] at e
  exact penalty_normal (deform_regular p.regular τ (d t τ.property)) z _ _ e

end

end Corrector

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Corrector.length_normal
#print axioms MigrationGeometry.Carrier.Corrector.penalty_normal
#print axioms MigrationGeometry.Carrier.Corrector.measurement
#print axioms MigrationGeometry.Carrier.Corrector.measured_free
#print axioms MigrationGeometry.Carrier.Corrector.deform_regular
#print axioms MigrationGeometry.Carrier.Corrector.deform_data
#print axioms MigrationGeometry.Carrier.Corrector.Correction.nonzero
#print axioms MigrationGeometry.Carrier.Corrector.Correction.exact
#print axioms MigrationGeometry.Carrier.Corrector.Correction.normal
