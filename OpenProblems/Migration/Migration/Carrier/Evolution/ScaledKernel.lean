import Migration.Carrier.Evolution.UniformMoments

/-! # Exact time propagator at arbitrary slow clock speed with no division by a time increment -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d : ℝ} {c : ℝ × ℝ → ℝ} {s t r x : ℝ} {σ ν : ℝ}

def propagator (c : ℝ × ℝ → ℝ) (σ ν t s x : ℝ) : ℂ :=
  Real.exp (-ν * ∫ u in s..t, c (σ*u,x))

def weighted (c : ℝ × ℝ → ℝ) (σ ν t s x : ℝ) : ℂ :=
  (c (σ*t,x) : ℂ) * propagator c σ ν t s x

def weightedProfile (c : ℝ × ℝ → ℝ) (d : ℝ) (p : Window × ℝ) :=
  (c (p.1.2.2,p.2) : ℂ) * profile c d p

theorem scaled_along (c : ℝ × ℝ → ℝ) (σ s t x : ℝ) :
    (∫ u in s..t, c (σ*u,x)) = (t-s)*along c (σ*s) (σ*t) x := by
  let f := fun y : ℝ × ℝ => c (σ*y.1,y.2)
  rw [show (∫ u in s..t, c (σ*u,x)) = _ from integral_along f s t x]
  simp only [along,f,mul_add,mul_sub,← mul_assoc]

theorem propagator_eq (c : ℝ × ℝ → ℝ) (σ ν t s x : ℝ) :
    propagator c σ ν t s x = damping c (σ*s) (σ*t) (ν*(t-s)) x := by
  rw [propagator,scaled_along,damping,neg_mul,neg_mul,mul_assoc]

namespace Rate
variable (h : Rate c A B d)
include h

theorem family : SmoothFamily (profile c d) := ⟨h.profile_smooth,h.profile_period⟩

theorem weighted_family : SmoothFamily (weightedProfile c d) := by
  refine ⟨?_,fun p x => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp (h.smooth.comp
      (contDiff_fst.snd.snd.prodMk contDiff_snd))).mul h.profile_smooth
  · simp only [weightedProfile,h.period,h.profile_period]

theorem split_kernel (a : σ*s ∈ Icc A B) (b : σ*t ∈ Icc A B) (j : 0 ≤ ν*(t-s)) :
    let r := ν*(t-s)
    let z : Window := ((1+r)⁻¹,σ*s,σ*t)
    (propagator c σ ν t s = fun x => (Real.exp (-d*r) : ℂ) * slice (profile c d) z x) ∧
    (weighted c σ ν t s = fun x => (Real.exp (-d*r) : ℂ) * slice (weightedProfile c d) z x) := by
  constructor
  · funext x
    rw [propagator_eq,h.factor a b j]
    rfl
  · funext x
    rw [weighted,propagator_eq,h.factor a b j,mul_left_comm]
    rfl

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.scaled_along
#print axioms MigrationGeometry.Carrier.Evolution.Rate.weighted_family
#print axioms MigrationGeometry.Carrier.Evolution.Rate.split_kernel
