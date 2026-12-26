import SolitonClassification.Remainders.SupportCorrections

/-! # Placement and orientation of the slow clock -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}

def direct (p : Circuit) (s e : ℝ) (i : e^2=1) : Motion where
  h := p.slow.h
  hp := p.slow.hp
  D := p.D
  Y t := (e:ℂ)*p.slow.Y (s+e*t)
  T t := p.slow.T (s+e*t)
  K t := e*p.slow.K (s+e*t)
  J t := p.slow.J (s+e*t)
  F t := e*p.slow.F (s+e*t)
  unit t := p.slow.unit _
  dY t := by
    have k : (e:ℂ)^2=1 := by exact_mod_cast i
    apply (((p.slow.dY _).scomp t ((hasDerivAt_const_mul e).const_add s)).const_mul
      (e:ℂ)).congr_deriv
    rw [Complex.real_smul,←mul_assoc,←sq,k,one_mul]
  dT t := by
    apply ((p.slow.dT _).scomp t ((hasDerivAt_const_mul e).const_add s)).congr_deriv
    rw [Complex.real_smul,Complex.ofReal_mul]
    ring
  dK t := by
    apply (((p.slow.dK _).comp t ((hasDerivAt_const_mul e).const_add s)).const_mul e).congr_deriv
    linear_combination p.slow.h*p.slow.J (s+e*t)*i
  dJ t := by
    apply ((p.slow.dJ _).comp t ((hasDerivAt_const_mul e).const_add s)).congr_deriv
    rw [mul_pow,pow_succ e,i]
    ring
  project t := by
    have k := p.slow.project (s+e*t)
    change _=(_*conj (p.slow.D*_)-p.slow.D*_)/2
    simp only [Complex.ofReal_mul,map_mul,Complex.conj_ofReal] at k ⊢
    linear_combination (e:ℂ)*k

theorem direct_stress (p : Circuit) (s : ℝ) (i : e^2=1) (t : ℝ) :
    (direct p s e i).W t=p.slow.W (s+e*t) := by
  change (↑(e*p.slow.K (s+e*t):ℝ)^2/2+↑(p.slow.J (s+e*t))*Complex.I)*
    p.slow.T (s+e*t)=_
  rw [←Complex.ofReal_pow,mul_pow,i,one_mul,Complex.ofReal_pow]
  rfl

theorem max_slow (p : Circuit) (x : ℝ) : p.slow.w x≤1 := by
  rw [p.scaled_size,div_le_one p.Hp]
  exact p.peak _

def position (p : Circuit) (s : ℝ) := p.slow.Y s/(D:ℂ)
def vectorStress (p : Circuit) := momentum p.slow.W

structure Placed (p : Circuit) (d : Face) (δ s e t : ℝ) : Prop where
  sign : e^2=1
  frame : d.z=direct p s e sign
  cut : d.κ=δ
  atTime : d.time t=0

theorem place (p : Circuit) (s t : ℝ) (i : e^2=1) (u : 0<δ) (v : δ≤1) :
    ∃ d, Placed p d δ s e t := by
  let z := direct p s e i
  have a (x : ℝ) : z.w x≤1 := by
    rw [Motion.w,direct_stress]
    exact max_slow p _
  obtain ⟨f,h,g⟩ := dial_exists z a u v
  let d : Face := ⟨z,δ,u,v,a,(OrderIso.subRight t).trans f,
    fun x => HasDerivAt.comp_sub_const x t (g _)⟩
  refine ⟨d,i,rfl,rfl,?_⟩
  change f (t-t)=0
  rw [sub_self,h]

end

/-! ## Track the marked values in the new clock -/

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
namespace Placed
variable (m : Placed p d δ s e t)
include m

theorem U (x : ℝ) :
    d.U x=(e:ℂ)*position p (s+e*d.time x) := by
  rw [Face.U,m.frame,position,←mul_div_assoc]
  rfl

theorem V (x : ℝ) : d.V x=vectorStress p (s+e*d.time x) := by
  rw [Face.V,m.frame,vectorStress,momentum,momentum,radius,radius,direct_stress]

theorem start_U : d.U t=(e:ℂ)*position p s := by rw [m.U,m.atTime,mul_zero,add_zero]
theorem start_V : d.V t=vectorStress p s := by rw [m.V,m.atTime,mul_zero,add_zero]

theorem direction : |e|=1 := by
  rcases sq_eq_one_iff.mp m.sign with h|h <;> rw [h] <;> norm_num

theorem size (x : ℝ) : ‖d.U x‖=‖position p (s+e*d.time x)‖ := by
  rw [m.U,norm_mul,Complex.norm_real,Real.norm_eq_abs,m.direction,one_mul]
theorem start_size : ‖d.U t‖=‖position p s‖ := by rw [m.size,m.atTime,mul_zero,add_zero]
theorem start_radius : d.r t=radius p.slow.W s := by
  rw [←d.V_norm,m.start_V,vectorStress,momentum_norm]

theorem generator : d.z.D=p.D := by rw [m.frame];rfl
theorem peak : d.z.h=p.H := by rw [m.frame];rfl
end Placed

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.place
#print axioms ClosedSimilarity.Limits.Remainders.Placed.start_radius
#print axioms ClosedSimilarity.Limits.Remainders.Placed.start_size
