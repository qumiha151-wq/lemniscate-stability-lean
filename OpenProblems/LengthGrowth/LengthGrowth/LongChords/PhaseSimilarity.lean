import LengthGrowth.LongChords.HarmonicMotion

/-! # The effective phase equation and smooth similarity motions -/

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
namespace Similarity

namespace Shape
variable (Y : Shape)
def point (s : ℝ) : ℂ := Y.x s+(Y.y s:ℂ)*I
def T (s : ℝ) : ℂ := Y.U s+(Y.V s:ℂ)*I

theorem point_deriv (s : ℝ) : HasDerivAt Y.point (Y.T s) s :=
  (Y.dx s).ofReal_comp.add ((Y.dy s).ofReal_comp.mul_const I)

theorem direction_deriv (s : ℝ) :
    HasDerivAt Y.T ((Y.κ s:ℂ)*I*Y.T s) s := by
  apply ((Y.du s).ofReal_comp.add ((Y.dv s).ofReal_comp.mul_const I)).congr_deriv
  unfold T;push_cast
  linear_combination -(Y.κ s:ℂ)*(Y.V s:ℂ)*Complex.I_sq

theorem direction_norm (s : ℝ) : ‖Y.T s‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simpa [T,pow_two] using Y.unit s

theorem local_components (a b s : ℝ) :
    ((a:ℂ)+b*I)*Y.point s = ((Y.along a b s:ℂ)+(Y.support a b s:ℂ)*I)*Y.T s := by
  have h : Y.point s=((Y.g s:ℂ)+(Y.h s:ℂ)*I)*Y.T s := by
    apply Complex.ext <;> simp [point,T,g,Shape.h]
    · linear_combination -Y.x s*Y.unit s
    · linear_combination -Y.y s*Y.unit s
  rw [h,←mul_assoc]
  congr 1
  unfold along support
  push_cast
  linear_combination (b:ℂ)*(Y.h s:ℂ)*Complex.I_sq
end Shape

def velocity (X : ℝ×ℝ → ℂ) (t a : ℝ) := deriv (fun b => X (t,b)) a
def dual (z : ℂ) := z/(‖z‖:ℂ)^2

/-- Effective phase equation in the original fixed phase coordinate. -/
def Effective (γ : ℝ) (X : ℝ×ℝ → ℂ) (t a : ℝ) : Prop :=
  DifferentiableAt ℝ (fun x => X (t,x)) a ∧ velocity X t a ≠ 0 ∧
  ∃ D : ℂ, HasDerivAt (fun x => dual (velocity X t x)) D a ∧
    HasDerivAt (fun y => X (y,a)) (-3*(γ:ℂ)*D/(‖velocity X t a‖:ℂ)^2) t

def rotation (x : ℝ) := Complex.exp ((x:ℂ)*I)
def factor (l z : ℝ) := (l:ℂ)*rotation z

theorem factor_norm (p : 0<x) (y : ℝ) : ‖factor x y‖=x := by
  rw [factor,rotation,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos p]

end Similarity

end

/-! ## Smooth similarities in an arbitrary phase parametrization -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E D : ℝ} {e : ℂ}
namespace Similarity

open Coordinate
structure Motion (Y : Shape) where
  γ : ℝ
  γp : 0<γ
  J : Set ℝ
  op : IsOpen J
  con : IsPreconnected J
  P : ℝ
  X : ℝ×ℝ → ℂ
  diff : ∀ t∈J, ∀ a, DifferentiableAt ℝ X (t,a)
  solves : ∀ t∈J, ∀ a, Effective γ X t a
  q : ℝ×ℝ → ℝ
  smooth : ∀ t∈J, ∀ s, ContDiffAt ℝ 2 q (t,s)
  lift : ∀ t∈J, ∀ s,q (t,s+Y.L)=q (t,s)+P
  pos : ∀ t∈J, ∀ s,0<den q t s
  l : ℝ → ℝ
  θ : ℝ → ℝ
  lp : ∀ t∈J, 0<l t
  cl : ∀ t∈J, ContDiffAt ℝ 2 l t
  cr : ∀ t∈J, ContDiffAt ℝ 2 θ t
  trace : ∀ t∈J, ∀ s, X (t,q (t,s))=factor (l t) (θ t)*Y.point s

namespace Motion
variable {Y : Shape} (M : Motion Y)
def m (t : ℝ) := factor (M.l t) (M.θ t)
def rate (t : ℝ) := 3*M.γ/(M.l t)^4
def A (t : ℝ) := (M.l t)^3*deriv M.l t/(3*M.γ)
def B (t : ℝ) := (M.l t)^4*deriv M.θ t/(3*M.γ)

theorem nz (h : t∈M.J) : M.m t ≠ 0 := norm_ne_zero_iff.mp (by
  rw [m,factor_norm (M.lp t h)];exact (M.lp t h).ne')

theorem rate_pos (h : t∈M.J) : 0<M.rate t := by
  have := M.γp
  have := M.lp t h
  unfold rate
  positivity

theorem dm (h : t∈M.J) :
    HasDerivAt M.m (M.m t*(M.rate t:ℂ)*((M.A t:ℂ)+M.B t*I)) t := by
  have x := ((M.cl t h).differentiableAt (by norm_num)).hasDerivAt
  have y := ((M.cr t h).differentiableAt (by norm_num)).hasDerivAt
  apply (x.ofReal_comp.mul (y.ofReal_comp.mul_const I).cexp).congr_deriv
  have a : (M.γ:ℂ)≠0 := by exact_mod_cast M.γp.ne'
  have b : (M.l t:ℂ)≠0 := by exact_mod_cast (M.lp t h).ne'
  unfold m factor rotation rate A B
  push_cast;field_simp
end Motion
end Similarity

end

/-! ## The original spatial derivative and its dual -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

open Coordinate
namespace Motion
variable {Y : Shape} (M : Motion Y)

theorem space (h : t∈M.J) (s : ℝ) :
    velocity M.X t (M.q (t,s))=M.m t*Y.T s/(den M.q t s:ℂ) := by
  have n : (den M.q t s:ℂ)≠0 := by exact_mod_cast (M.pos t h s).ne'
  have v := (M.solves t h (M.q (t,s))).1.hasDerivAt
  have w : HasDerivAt (fun r => M.X (t,M.q (t,r))) (M.m t*Y.T s) s := by
    apply ((Y.point_deriv s).const_mul (M.m t)).congr_of_eventuallyEq
    exact Eventually.of_forall (M.trace t h)
  have z := (v.scomp s (h:=fun x => M.q (t,x)) (g₁:=fun a => M.X (t,a)) (dx ((M.smooth t h s).differentiableAt (by norm_num)))).unique w
  rw [Complex.real_smul,mul_comm] at z
  exact (eq_div_iff n).mpr z

theorem size (h : t∈M.J) (s : ℝ) :
    ‖velocity M.X t (M.q (t,s))‖=M.l t/den M.q t s := by
  rw [M.space h s,norm_div,norm_mul,Y.direction_norm,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (M.pos t h s),m,factor_norm (M.lp t h)]

theorem dual_space (h : t∈M.J) (s : ℝ) :
    dual (velocity M.X t (M.q (t,s))) =
      M.m t/(M.l t:ℂ)^2 * (Y.T s*(den M.q t s:ℂ)) := by
  have a : (den M.q t s:ℂ)≠0 := by exact_mod_cast (M.pos t h s).ne'
  have b : (M.l t:ℂ)≠0 := by exact_mod_cast (M.lp t h).ne'
  rw [dual,M.size h s,M.space h s,Complex.ofReal_div]
  field_simp
end Motion
end Similarity

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Similarity.Shape.local_components
#print axioms LengthGrowth.LongChords.Similarity.Motion.dm
#print axioms LengthGrowth.LongChords.Similarity.Motion.dual_space
