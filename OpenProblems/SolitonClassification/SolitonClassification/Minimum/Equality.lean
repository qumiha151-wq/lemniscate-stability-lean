import SolitonClassification.Minimum.Moments

/-! # Every copy of the Bernoulli curve has the same energy -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Turning
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Minimum

open BernoulliGeometry

/-- Differentiate equal parametrized positions once, before changing
variables in any integrals. -/
theorem direction_match {C : ClosedUnitFrenetCurve} {s d : ℝ} {R : ℂ}
    (dp : 0<d) (h : ∀ t,position C (s+d*arc t) =
      position C s+(d:ℂ)*R*beta t) (t : ℝ) :
    direction C (s+d*arc t)=R*tangent t := by
  have m : (fun t => position C (s+d*arc t)) =
      (fun t => position C s+(d:ℂ)*R*beta t) := funext h
  have a := (dposition C (s+d*arc t)).scomp t (((arc_deriv t).const_mul d).const_add s)
  rw [Function.comp_def,m] at a
  have b := a.unique (((dbeta t).const_mul ((d:ℂ)*R)).const_add (position C s))
  simp only [Complex.real_smul,Complex.ofReal_mul] at b
  have e : ((d:ℂ)*(speed t:ℂ))≠0 := by exact_mod_cast (mul_pos dp (speed_pos t)).ne'
  apply mul_left_cancel₀ e
  rw [b];ring

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

open BernoulliGeometry

theorem curvature_match {C : ClosedUnitFrenetCurve} {s d : ℝ} {R : ℂ}
    (dp : 0<d) (h : ∀ t,position C (s+d*arc t) =
      position C s+(d:ℂ)*R*beta t) (t : ℝ) :
    d*C.k (s+d*arc t)=curvature t := by
  have m : (fun t => direction C (s+d*arc t)) =
      (fun t => R*tangent t) := funext (direction_match dp h)
  have a := (ddirection C (s+d*arc t)).scomp t (((arc_deriv t).const_mul d).const_add s)
  rw [Function.comp_def,m] at a
  have b := a.unique ((dtangent t).const_mul R)
  simp only [Complex.real_smul,Complex.ofReal_mul] at b
  have e : direction C (s+d*arc t)≠0 := by
    intro l
    have i := direction_unit C (s+d*arc t);rw [l,norm_zero] at i;norm_num at i
  have z : (speed t:ℂ)≠0 := by exact_mod_cast (speed_pos t).ne'
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero z Complex.I_ne_zero) e)
  rw [Complex.ofReal_mul]
  rw [direction_match dp h] at b ⊢
  linear_combination b

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

open BernoulliGeometry

theorem integral_scale {C : ClosedUnitFrenetCurve} {s d : ℝ} {R : ℂ}
    (dp : 0<d) (p : C.period=d*arc (2*π))
    (h : ∀ t,position C (s+d*arc t) = position C s+(d:ℂ)*R*beta t) :
    d*Physical.bending C=(∫ t in (0:ℝ)..2*π,curvature t^2*speed t) := by
  have r : Function.Periodic (fun t => C.k t^2) C.period :=
    C.periodic_k.comp (fun x => x^2)
  have g (t : ℝ) : HasDerivAt (fun t => s+d*arc t) (d*speed t) t :=
    ((arc_deriv t).const_mul d).const_add s
  have e := intervalIntegral.integral_comp_mul_deriv (a:=(0:ℝ)) (b:=2*π)
    (fun t _ => g t) (sc.const_mul d).continuousOn (C.continuous_k.fun_pow 2)
  simp only [Function.comp_apply,arc_zero,mul_zero,add_zero,←p] at e
  rw [r.intervalIntegral_add_eq s 0,zero_add] at e
  rw [Physical.bending,C.positionCurvature_eq,←e,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [←curvature_match dp h];ring

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

open BernoulliGeometry Endpoint

theorem once_energy {C : ClosedUnitFrenetCurve} {α x y : ℝ}
    (h : Once C α x y) : C.period*Physical.bending C=36*π := by
  obtain ⟨s,d,R,dp,_,_,_,_,p,w⟩ := h
  rw [p,mul_comm d,mul_assoc,integral_scale dp p w,exact_product]

theorem once_turn {C : ClosedUnitFrenetCurve} {α x y : ℝ}
    (h : Once C α x y) :
    (∫ t in (0:ℝ)..C.period,C.positionCurvature t)=0 := by
  obtain ⟨s,d,R,dp,_,_,_,_,p,w⟩ := h
  have g (t : ℝ) : HasDerivAt (fun t => s+d*arc t) (d*speed t) t :=
    ((arc_deriv t).const_mul d).const_add s
  have e := intervalIntegral.integral_comp_mul_deriv (a:=(0:ℝ)) (b:=2*π)
    (fun t _ => g t) (sc.const_mul d).continuousOn C.continuous_k
  simp only [Function.comp_apply,arc_zero,mul_zero,add_zero,←p] at e
  rw [C.periodic_k.intervalIntegral_add_eq s 0,zero_add] at e
  have j (t : ℝ) : C.k (s+d*arc t)*(d*speed t) = 3*(height t^1*speed t) := by
    rw [mul_left_comm,←mul_assoc,curvature_match dp w,curvature,pow_one];ring
  rw [C.positionCurvature_eq,←e]
  simp only [j,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => atan_d t)
    (((hc.pow 1).mul sc).intervalIntegrable _ _)]
  simp

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

open Paired Endpoint Physical

theorem separation : 4*π^2 < 36*π := by
  nlinarith only [pi_lt_d4,pi_gt_d4,pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2]

/-- Sharp threshold and the exact equality conditions, with no winding
assumption, no sign constraint and no prior location of the centre. -/
theorem minimum_law {C : ClosedUnitFrenetCurve} {α b u v : ℝ}
    (h : Similarity C α b u v) (n : ¬ Round C) :
    36*π ≤ C.period*bending C ∧
    (C.period*bending C=36*π ↔ b=0 ∧ 0<α ∧ Once C α (-u/α) (-v/α)) := by
  have f (c : C.period*bending C ≤ 36*π) := (alternatives C h c).resolve_left n
  constructor
  · exact le_of_not_gt (fun i => i.ne (once_energy (f i.le).2.2))
  · exact ⟨fun i => f i.le,fun i => once_energy i.2.2⟩

theorem strict_circle {C : ClosedUnitFrenetCurve} {α b u v : ℝ}
    (h : Similarity C α b u v) :
    C.period*bending C < 36*π ↔ Round C := by
  refine ⟨fun g => Classical.byContradiction fun n => g.not_ge (minimum_law h n).1,fun r => ?_⟩
  rw [r.energy];exact separation

end ClosedSimilarity.Minimum

#print axioms ClosedSimilarity.Minimum.direction_match
#print axioms ClosedSimilarity.Minimum.curvature_match
#print axioms ClosedSimilarity.Minimum.integral_scale
#print axioms ClosedSimilarity.Minimum.once_energy
#print axioms ClosedSimilarity.Minimum.once_turn
#print axioms ClosedSimilarity.Minimum.minimum_law
#print axioms ClosedSimilarity.Minimum.strict_circle
