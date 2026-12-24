import SolitonClassification.Excess.TwoEnds
import SolitonClassification.Limits.ClosedPeriod
import SolitonClassification.Limits.LengthScale
import SolitonClassification.Limits.LoadFormula

/-! # Both local coordinate systems and their common reading at the maximum of stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

open Spiral Spiral.Frame
open Ray (waveHeight endTime)
variable {p : Profile} {e s t a b u r : ℝ} {v : Vector4}

/-- Physical scale of the fast arclength. The reference radius is D A. -/
def unit (p : Profile) := ((D*p.A)^((1:ℝ)/3))⁻¹
def parameter (e t : ℝ) := e*(D*t-halfTime)
def sample (p : Profile) (e t : ℝ) :=
  rescale (e*unit p) (data (p.c.centeredSupportProfile p.law) (p.arcAt (parameter e t)))

theorem unit_pos (p : Profile) : 0<unit p :=
  inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos D_pos p.Ap) _)

theorem unit_cube (p : Profile) : unit p^3=(D*p.A)⁻¹ := by
  rw [unit,inv_pow,←Real.rpow_mul_natCast (mul_pos D_pos p.Ap).le]
  norm_num

theorem unit_cancel (p : Profile) : D*p.A*unit p^3=1 := by
  rw [unit_cube,mul_inv_cancel₀ (mul_pos D_pos p.Ap).ne']

theorem signed_cube (h : e^2=1) (p : Profile) :
    (e*unit p)^3=e/(D*p.A) := by
  rw [mul_pow,unit_cube,pow_succ e,h,one_mul,div_eq_mul_inv]

theorem parameter_c (e : ℝ) : Continuous (parameter e) := by unfold parameter;fun_prop

theorem center_eq : D*Ray.center=halfTime := by
  rw [Ray.center,←cross_duration]
  rw [mul_one_div,mul_div_cancel_left₀ _ γ_pos.ne']

@[simp] theorem center_param (e : ℝ) : parameter e Ray.center=0 := by
  rw [parameter,center_eq,sub_self,mul_zero]

theorem arc_shift (p : Profile) (e s x : ℝ) :
    p.arcAt (parameter e (s+(unit p^2)^2*x)) =
      p.arcAt (parameter e s)+(e*unit p)*x := by
  unfold Profile.arcAt parameter
  linear_combination e*unit p*x*unit_cancel p

theorem sample_d (p : Profile) (h : e^2=1) (s : ℝ) :
    Solves (driven ((unit p^2)^2*p.a) ((unit p^2)^2*p.b))
      (fun x => sample p e (s+(unit p^2)^2*x)) := by
  let w := data (p.c.centeredSupportProfile p.law)
  have d := data_ode (p.c.centeredSupportProfile p.law)
  have a : Solves (driven p.a p.b) (fun x => w (p.arcAt (parameter e s)+x)) := by
    intro t
    apply ((d _).scomp t ((hasDerivAt_id' t).const_add _)).congr_deriv
    rw [one_smul]
  have g := rescale_ode a (e*unit p)
  rw [show (e*unit p)^4=(unit p^2)^2 by rw [show 4=2*2 from rfl,pow_mul,mul_pow,h,one_mul]] at g
  simp only [sample,arc_shift]
  exact g

theorem rescale_c (s : ℝ) : Continuous (rescale s) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [rescale] <;> fun_prop

def chart (p : Profile) (e : ℝ) (h : e^2=1) : Layer where
  d := unit p^2
  a := p.a
  b := p.b
  dp := sq_pos_of_pos (unit_pos p)
  z := sample p e
  cont := (rescale_c _).comp
    ((continuous_iff_continuousAt.mpr (fun s =>
      (data_ode (p.c.centeredSupportProfile p.law) s).continuousAt)).comp
    ((continuous_iff_continuousAt.mpr (fun s => (p.arcAt_d s).continuousAt)).comp (parameter_c _)))
  ode := sample_d p h

end

/-! ## Exact load and stress formulas in both arclength orientations -/

section

open Spiral Spiral.Frame
open Ray (waveHeight endTime)
variable {p : Profile} {e s t a b u r : ℝ} {v : Vector4}

theorem load_scale (v : Vector4) (r : ℝ) :
    loadVector (rescale r v)=(r:ℂ)^3*loadVector v := by
  simp [loadVector,rescale]
  ring

theorem stress_scale (v : Vector4) (r : ℝ) :
    stressVector (rescale r v)=(r:ℂ)^2*stressVector v := by
  simp [stressVector,rescale]
  ring

theorem scaled_load (p : Profile) (h : e^2=1) (t : ℝ) :
    loadVector (sample p e t) =
      (e:ℂ)/D*(p.D*p.slow.Y (parameter e t)*conj (p.slow.T (parameter e t))) := by
  rw [←p.physical_load,sample,load_scale]
  let s := p.arcAt (parameter e t)
  change _*((p.orbit.G s:ℂ)+↑(-p.orbit.F s)*Complex.I)=
    (e:ℂ)/D*(↑(p.orbit.G s/p.A:ℝ)-↑(p.c.force s/p.A:ℝ)*Complex.I)
  rw [p.orbit_force,←Complex.ofReal_pow,signed_cube h]
  push_cast
  ring

theorem cancel_sq (p : Profile) :
    ((unit p:ℂ)^2)^2*(unit p:ℂ)^2=((D:ℂ)*p.A)⁻¹^2 := by
  have h : (unit p:ℂ)^3=((D:ℂ)*p.A)⁻¹ := by exact_mod_cast unit_cube p
  rw [← h]
  ring

def raw (p : Profile) (e t : ℝ) := -p.slow.T (parameter e t)

theorem scaled_stress (p : Profile) (h : e^2=1) (t : ℝ) :
    layerStress (chart p e h) t (raw p e t) = -p.slow.W (parameter e t)/(D:ℂ)^2 := by
  let s := p.arcAt (parameter e t)
  have g : (e:ℂ)^2=1 := by exact_mod_cast h
  change (↑(unit p^2):ℂ)^2*stressVector (sample p e t)*(-p.T s) =
    -((↑(p.c.k s/p.A:ℝ)^2/2+↑(p.c.v s/p.A^2:ℝ)*Complex.I)*p.T s)/(D:ℂ)^2
  rw [sample,stress_scale,Complex.ofReal_pow,Complex.ofReal_mul,mul_pow (e:ℂ),
    g,one_mul,←mul_assoc,cancel_sq]
  change _*((p.c.k s^2/2:ℝ)+(p.c.v s:ℂ)*Complex.I)*_=_
  push_cast
  ring

end

/-! ## Align the position and stress to a fixed limiting direction -/

section

open Spiral Spiral.Frame
open Ray (waveHeight endTime)
variable {p : Profile} {e s t a b u r : ℝ} {v : Vector4}

def point (p : Profile) (e : ℝ) (E : ℂ) (t : ℝ) :=
  -(e:ℂ)*p.slow.Y (parameter e t)*conj E/D
def tangent (p : Profile) (e : ℝ) (E : ℂ) (t : ℝ) := raw p e t*conj E

theorem tangent_norm (p : Profile) (e : ℝ) {E : ℂ} (g : ‖E‖=1) (t : ℝ) :
    ‖tangent p e E t‖=1 := by
  rw [tangent,raw,norm_mul,norm_neg,p.slow.unit,RCLike.norm_conj,g,one_mul]

theorem point_d (p : Profile) (h : e^2=1) (E : ℂ) (t : ℝ) :
    HasDerivAt (point p e E) (tangent p e E t) t := by
  have d : HasDerivAt (parameter e) (e*D) t :=
    ((hasDerivAt_const_mul D).sub_const halfTime).const_mul _
  apply (((((p.slow.dY _).scomp t d).const_mul (-(e:ℂ))).mul_const
    (conj E)).div_const (D:ℂ)).congr_deriv
  have a : (e:ℂ)^2=1 := by exact_mod_cast h
  have b := Complex.ofReal_ne_zero.mpr D_pos.ne'
  rw [Complex.real_smul,Complex.ofReal_mul,tangent,raw]
  field_simp
  linear_combination -p.slow.T (parameter e t)*conj E*a

theorem point_load (p : Profile) (h : e^2=1) {E : ℂ} (i : ‖E‖=1) (t : ℝ) :
    loadVector (sample p e t)=p.D*point p e E t*conj (tangent p e E t) := by
  rw [scaled_load p h,point,tangent,raw,map_mul,starRingEnd_self_apply,map_neg]
  have a : E*conj E=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,i];simp
  calc
    _ = _ * (E*conj E) := (mul_one _).symm.trans (by rw [a])
    _ = _ := by ring

theorem point_stress (p : Profile) (h : e^2=1) (E : ℂ) (t : ℝ) :
    layerStress (chart p e h) t (tangent p e E t) =
      -p.slow.W (parameter e t)*conj E/(D:ℂ)^2 := by
  rw [tangent,layerStress,←mul_assoc]
  rw [←layerStress,scaled_stress]
  ring

end

/-! ## Exact transverse displacement at the maximum of stress -/

section

open Spiral Spiral.Frame
open Ray (waveHeight endTime)
variable {p : Profile} {e s t a b u r : ℝ} {v : Vector4}

def initial (p : Profile) := p.slow.Y 0*conj (p.slow.W 0)/(D:ℂ)
def rotated (p : Profile) := (p.D*initial p).im

theorem cross_formula (p : Vector4) :
    (loadVector p*conj (stressVector p)).im=side p := by
  rw [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  unfold loadVector stressVector side
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem impact_eq (p : Vector4) : impact p=side p/root p := by
  unfold impact across
  by_cases i : root p=0
  · rw [i,zero_mul,div_zero]
  rw [←root_sq]
  field_simp

theorem at_peak (p : Profile) (h : e^2=1) :
    layerStress (chart p e h) Ray.center (tangent p e (p.slow.W 0) Ray.center) =
      -1/(D:ℂ)^2 := by
  rw [point_stress,center_param,neg_mul,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    show ‖p.slow.W 0‖=1 from p.slow_peak,one_pow,Complex.ofReal_one]

theorem root_peak (p : Profile) (h : e^2=1) :
    unit p^2*root (sample p e Ray.center)=1/D := by
  apply (sq_eq_sq₀ (by have := unit_pos p;unfold root;positivity)
    (one_div_pos.mpr D_pos).le).mp
  have m := congrArg norm (at_peak p h)
  rw [layer_norm _ _ (tangent_norm p e (E:=p.slow.W 0) p.slow_peak _),
    norm_div,norm_neg,norm_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos D_pos] at m
  rw [mul_pow,root_sq,div_pow,one_pow]
  exact m

theorem peak_side (p : Profile) (h : e^2=1) :
    (unit p^2)^2*side (sample p e Ray.center)=e*rotated p/D^2 := by
  let U := tangent p e (p.slow.W 0) Ray.center
  have a : U*conj U=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,
      tangent_norm p e (E:=p.slow.W 0) p.slow_peak];simp
  let z := sample p e Ray.center
  have b : loadVector z=p.D*(-(e:ℂ)*initial p)*conj U := by
    unfold z
    rw [point_load p h (E:=p.slow.W 0) p.slow_peak,point,center_param,initial]
    unfold U;ring
  have v : (↑(unit p^2):ℂ)^2*stressVector z*U= -1/(D:ℂ)^2 := at_peak p h
  have q : (↑((unit p^2)^2):ℂ)*(loadVector z*conj (stressVector z)) =
      (e:ℂ)*(p.D*initial p)/↑(D^2:ℝ) := by
    rw [Complex.ofReal_pow,b]
    calc
      _ = p.D*(-(e:ℂ)*initial p)*conj ((↑(unit p^2):ℂ)^2*stressVector z*U) := by
        rw [map_mul,map_mul,map_pow,Complex.conj_ofReal]
        ring
      _ = _ := by rw [v,map_div₀,map_neg,map_one,map_pow,Complex.conj_ofReal,
        Complex.ofReal_pow];ring
  have y := congrArg Complex.im q
  rw [Complex.im_ofReal_mul,cross_formula,Complex.div_ofReal_im,
    Complex.im_ofReal_mul] at y
  exact y

theorem kick_at (p : Profile) (h : e^2=1) :
    kick (chart p e h) Ray.center=e*rotated p/(D*unit p^2) := by
  change impact (sample p e Ray.center)=_
  rw [impact_eq,←mul_div_mul_left _ _ (sq_pos_of_pos (unit_pos p)).ne',root_peak p h]
  have x := unit_pos p
  have y := D_pos
  have z := peak_side p h
  field_simp at z ⊢
  linarith only [z]

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.unit_cube
#print axioms ClosedSimilarity.Limits.Excess.sample_d
#print axioms ClosedSimilarity.Limits.Excess.scaled_load
#print axioms ClosedSimilarity.Limits.Excess.scaled_stress
#print axioms ClosedSimilarity.Limits.Excess.point_d
#print axioms ClosedSimilarity.Limits.Excess.point_load
#print axioms ClosedSimilarity.Limits.Excess.point_stress
#print axioms ClosedSimilarity.Limits.Excess.peak_side
#print axioms ClosedSimilarity.Limits.Excess.kick_at
