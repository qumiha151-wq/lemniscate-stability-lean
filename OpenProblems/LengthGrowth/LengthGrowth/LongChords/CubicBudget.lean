import LengthGrowth.LongChords.CubicTest

/-! # Uniform estimates on the cubic errors -/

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

open Oscillation.Rotor.Moments
namespace Cubic
variable {ρ p r r' φ φ' φ'' u f a m h h' h'' ε q : ℝ}

theorem Test.pdd (w : Test) : Periodic w.dd := by
  have j : deriv w.d=w.dd := funext fun x => (w.second x).deriv
  rw [←j]
  exact actual_deriv_periodic w.pd (fun x => (w.second x).differentiableAt)

def prices (k₀ : Jet) (w : Test) (ε a u p : ℝ) (v : Pair) (y : ℝ) :=
  |u^3*k₀.h v*w.value y|+|R₂ u (k₀.h v) (w.value y)|+
    |R₁ ε a u p (k₀.h v) (k₀.d v) (w.d y) (w.dd y)|+|Rq u (k₀.h v) (w.d y)|

def Controlled (k₀ : Jet) (w : Test) (K B : ℝ) : Prop :=
  ∀ ε∈Icc (0:ℝ) 1,∀ a∈Icc (0:ℝ) K,∀ u p : ℝ,|u|≤K → |p|≤K →
    ∀ v : Pair,|v.1|≤1 → |v.2|≤1 → ∀ y,prices k₀ w ε a u p v y≤B

theorem control (k₀ : Jet) (w : Test) (K : ℝ) : ∃ B : ℝ,1≤B ∧ Controlled k₀ w K B := by
  let A := Icc (-K) K
  let U := Icc (-1:ℝ) 1
  let Q := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) K ×ˢ A ×ˢ A ×ˢ (U ×ˢ U) ×ˢ Icc (0:ℝ) 1
  have c : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc))))
  let F := fun z : ℝ×ℝ×ℝ×ℝ×Pair×ℝ =>
    prices k₀ w z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2
  have ct : Continuous F := by
    have a := k₀.ch
    have b := k₀.cd
    have d := w.cv
    have e := w.cd
    have f := w.continuous
    unfold F prices R₂ R₁ C₀ Rq
    fun_prop
  obtain ⟨B,l⟩ := c.exists_bound_of_continuousOn ct.continuousOn
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro ε i a h u p v z t m n y
  obtain ⟨j,s,_⟩ := existsUnique_sub_zsmul_mem_Ico (show (0:ℝ)<1 by norm_num) y 0
  rw [zero_add] at s
  have q := l (ε,a,u,p,t,y-j • (1:ℝ)) ⟨i,h,abs_le.mp v,abs_le.mp z,
    ⟨abs_le.mp m,abs_le.mp n⟩,Ico_subset_Icc_self s⟩
  simp only [Real.norm_eq_abs,F,prices,w.pv.sub_zsmul_eq j,w.pd.sub_zsmul_eq j,
    w.pdd.sub_zsmul_eq j] at q
  exact (le_abs_self _).trans (q.trans (le_max_right _ _))

end Cubic
end Label
end Material
end Recovery

end

/-! ## Bounding the drift and cubic error -/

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

open Oscillation.Rotor.Moments
namespace Cubic
variable {ρ p r r' φ φ' φ'' u f a m h h' h'' ε q : ℝ}

namespace Row


variable {z : Row P ε} {k₀ : Jet} {w : Test} (h₀ : z.sample.Bounds c K)
include h₀

theorem gauge (l : price c K≤C) (x) :
    |z.sample.density.drift x|≤C*(z.sample.diss+ε^2) := by
  let v := z.lane.axis h₀ z.offset
  let u := v.frame l (h:=1) ⟨h₀.small,le_rfl⟩
  have k := u.gauge v.pq (z.lane.integrals h₀ z.offset).2
    (z.sample.density.code x+z.offset)
  have a : v.cost=z.sample.diss := (z.lane.integrals h₀ z.offset).1
  change |z.sample.density.drift
    (z.sample.density.param z.offset (z.sample.density.code x+z.offset))|≤C*(v.cost+ε^2) at k
  rwa [z.sample.density.left,a] at k

variable {B : ℝ}
theorem estimated (e : Controlled k₀ w K B) (x) :
    |z.density k₀ w x|≤ε*z.sample.ρ x*B ∧
    |z.remainder k₀ w x|≤z.sample.ρ x*(B*(2*(z.sample.f x)^2+1+|z.sample.density.drift x|)) := by
  have i := z.sample.high
  have p := z.sample.speed x
  have j := z.sample.density.mp
  have a := e ε ⟨i.le,h₀.small⟩ z.invM
    ⟨inv_nonneg.mpr j.le,by rw [invM,←one_div];exact h₀.inverse⟩
    _ _ (h₀.height x) (h₀.momentum x) (z.angle x) (z.lane.normT x) (z.lane.normN x) (z.labelY x)
  unfold prices at a
  have g {x y z w : ℝ} (h : |x|+|y|+|z|+|w|≤B) :
      |x|≤B ∧ |y|≤B ∧ |z|≤B ∧ |w|≤B := by
    have l := abs_nonneg x
    have r := abs_nonneg y
    have m := abs_nonneg z
    have v := abs_nonneg w
    constructor
    · linarith
    exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨m,n,r,l⟩ := g a
  constructor
  · rw [density,mul_assoc (ε*z.sample.ρ x),mul_assoc (ε*z.sample.ρ x),abs_mul,
      abs_of_pos (mul_pos i p)]
    exact mul_le_mul_of_nonneg_left m (mul_pos i p).le
  · rw [remainder,abs_mul,abs_of_pos p]
    apply mul_le_mul_of_nonneg_left _ p.le
    unfold error
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (z.sample.f x))]
    have b := (abs_nonneg _).trans n
    have v : |z.sample.f x|≤z.sample.f x^2+1 :=
      by nlinarith [sq_abs (z.sample.f x),sq_nonneg (|z.sample.f x|-1)]
    linarith only [mul_le_mul_of_nonneg_right n (sq_nonneg (z.sample.f x)),
      mul_le_mul_of_nonneg_right r (abs_nonneg (z.sample.f x)),mul_le_mul_of_nonneg_left v b,
      mul_le_mul_of_nonneg_right l (abs_nonneg (z.sample.density.drift x))]

end Row
end Cubic
end Label
end Material
end Recovery

end

/-! ## End terms and remainders in the loss budget -/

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

open Oscillation.Rotor.Moments
namespace Cubic
variable {ρ p r r' φ φ' φ'' u f a m h h' h'' ε q : ℝ}

variable {B : ℝ}

namespace Row
variable {z : Row P ε} {k₀ : Jet} {w : Test} (h₀ : z.sample.Bounds c K)
include h₀

theorem primitive_size (m : 1≤B) (e : Controlled k₀ w K B) :
    |prim (z.density k₀ w) P|≤ε*B*K := by
  have cr : Continuous (z.density k₀ w) := by
    have f := z.sample.cr
    have h := z.sample.cu
    have c := k₀.ch.comp z.angle_ct
    have d := w.cv.comp z.coord_ct
    simp only [Function.comp_def] at c d
    unfold density
    fun_prop
  have i := z.sample.period.le
  have cp : Continuous (fun x => ε*z.sample.ρ x*B) :=
    (continuous_const.mul z.sample.cr).mul continuous_const
  apply (intervalIntegral.abs_integral_le_integral_abs i).trans
  apply (intervalIntegral.integral_mono_on i (cr.abs.intervalIntegrable _ _)
    (cp.intervalIntegrable _ _) (fun x _ => (estimated h₀ e x).1)).trans
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,mul_right_comm]
  have p := z.sample.high
  exact mul_le_mul_of_nonneg_left h₀.len (by positivity)

theorem residual_size (l : price c K≤C) (pC : 1≤C) (m : 1≤B) (e : Controlled k₀ w K B) :
    |prim (z.remainder k₀ w) P|≤B*(2+K*(1+C))*(1+z.sample.diss) := by
  let d := z.sample.diss
  have a := z.sample.cr
  have b := z.sample.df.continuous
  have k := h₀.large
  have v : Continuous (fun x => z.sample.ρ x*z.sample.f x^2) := a.mul (b.pow 2)
  have r : 0≤d := intervalIntegral.integral_nonneg z.sample.period.le
    (fun t _ => mul_nonneg (z.sample.speed t).le (sq_nonneg _))
  let L := 1+C*(d+1)
  have j : Continuous (fun x => 2*(z.sample.ρ x*z.sample.f x^2)) := continuous_const.mul v
  have y : Continuous (fun x => z.sample.ρ x*L) := a.mul continuous_const
  have p : Continuous (fun x => B*(2*(z.sample.ρ x*z.sample.f x^2)+z.sample.ρ x*L)) :=
    continuous_const.mul (j.add y)
  have i := z.sample.period.le
  apply (intervalIntegral.abs_integral_le_integral_abs i).trans
  apply (intervalIntegral.integral_mono_on i
    ((z.continuous k₀ w).2.2.abs.intervalIntegrable _ _) (p.intervalIntegrable _ _) _).trans
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (j.intervalIntegrable _ _)
      (y.intervalIntegrable _ _),intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const]
    change B*(2*d+z.sample.len*L)≤B*(2+K*(1+C))*(1+d)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have v₀ : 0≤L := by unfold L;positivity
    have u := mul_le_mul_of_nonneg_right h₀.len v₀
    unfold L at u ⊢
    nlinarith only [u,mul_nonneg (zero_le_one.trans k) r]
  · intro t _
    apply (estimated h₀ e t).2.trans
    have s := z.sample.speed t
    rw [show B*(2*(z.sample.ρ t*z.sample.f t^2)+z.sample.ρ t*L)=
      z.sample.ρ t*(B*(2*z.sample.f t^2+L)) by ring]
    apply mul_le_mul_of_nonneg_left _ s.le
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have b := gauge h₀ l t
    have f := mul_le_mul_of_nonneg_left (pow_le_one₀ z.sample.high.le h₀.small (n:=2))
      (zero_le_one.trans pC)
    unfold L d
    linarith only [f,b]
end Row
end Cubic
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.control
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.Row.gauge
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.Row.estimated
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.Row.primitive_size
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.Row.residual_size
