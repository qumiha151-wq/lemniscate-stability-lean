import SolitonClassification.ZeroBernoulliRadius

noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle.Bernoulli
open SolitonClassification.Rotating BernoulliGeometry Complex
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem euler_one (u : ℝ) :
    Complex.exp ((-(Real.arctan (Real.cos u)):ℝ)*I)=phase u := by
  rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp only [Real.cos_neg,Real.sin_neg,Real.cos_arctan,Real.sin_arctan]
  dsimp only [phase,root]
  push_cast
  ring

private theorem tangent_formula (s : ℝ) :
    (Real.cos (turn s):ℂ)+(Real.sin (turn s):ℂ)*I= -I*tangent (phaseAngle s) := by
  let u:=phaseAngle s
  have e : ((turn s:ℝ):ℂ)*I= (3:ℕ)*((-(Real.arctan (Real.cos u)):ℝ)*I) := by
    dsimp only [turn,u];push_cast;ring
  rw [Complex.ofReal_cos,Complex.ofReal_sin,←Complex.exp_mul_I,e,Complex.exp_nat_mul,euler_one]
  dsimp only [tangent,u]
  linear_combination (phase (phaseAngle s))^3*I_sq

def Z (L s : ℝ) : ℂ := (rotatingX (seed (parameters L)) s:ℂ)+(rotatingY (seed (parameters L)) s:ℂ)*I

theorem position_formula (L s : ℝ) :
    Z L s= -I*(d:ℂ)*beta (phaseAngle s) := by
  have tube (t : ℝ) : rotatingTrajectory (seed (parameters L)) t∈outerTube := by rw [trajectory];exact model_mem t
  have dZ (t : ℝ) : HasDerivAt (Z L) (-I*tangent (phaseAngle t)) t := by
    obtain ⟨hx,hy⟩:=rotating_position_derivatives tube t
    have ang : rotatingAngle (seed (parameters L)) t=turn t := by
      change rotatingTrajectory (seed (parameters L)) t 5=_;rw [trajectory];rfl
    simpa only [ang,tangent_formula,Z,Pi.add_apply] using! hx.ofReal_comp.add (hy.ofReal_comp.mul_const I)
  have db (t : ℝ) : HasDerivAt (fun z => -I*(d:ℂ)*beta (phaseAngle z)) (-I*tangent (phaseAngle t)) t := by
    convert! ((canonical_dpos (clock t)).scomp t (clock_deriv t)).const_mul (-I*(d:ℂ)) using 1
    simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,phaseAngle]
    field_simp [show (d:ℂ)≠0 by exact_mod_cast d_pos.ne']
  have eq (t : ℝ) : HasDerivAt (fun z => Z L z-(-I*(d:ℂ)*beta (phaseAngle z))) 0 t := by
    simpa only [sub_self,Pi.sub_apply] using! (dZ t).sub (db t)
  have con := is_const_of_deriv_eq_zero (fun t=>(eq t).differentiableAt) (fun t=>(eq t).deriv) s 0
  have a : phaseAngle 0=Real.pi/2 := by simp [phaseAngle,clock]
  have bz : beta (Real.pi/2)=1 := by simp [beta_formula]
  have base : Z L 0= -I*(d:ℂ) := by
    simp [Z,rotatingX,rotatingY,profileX,profileY,rotatingAngle,rotatingP,rotatingQ,seed,parameters,start,
      rotatingTrajectory_zero];ring
  change Z L s-(-I*(d:ℂ)*beta (phaseAngle s))=Z L 0-(-I*(d:ℂ)*beta (phaseAngle 0)) at con
  rw [base,a,bz,mul_one,sub_self] at con;exact sub_eq_zero.mp con

#print axioms position_formula
end ClosedSimilarity.AxisReturn.ZeroAngle.Bernoulli
