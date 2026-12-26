import LengthGrowth.LongChords.ReverseStress

/-! # The periodic corrector for the scalar length -/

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
namespace Oscillation
open Planar
variable {β T P₀ : ℝ} {U₀ : ℝ → ℝ}

def centred (U₀ : ℝ → ℝ) (β : ℝ) (p : ℝ) := U₀ p^2/2-β

structure Orbit (P₀ β : ℝ) (U₀ : ℝ → ℝ) : Prop where
  length : 0<P₀
  mean_pos : 0<β
  cont : Continuous U₀
  per : Function.Periodic U₀ P₀
  mean : (∫ y in 0..P₀,U₀ y^2/2)=P₀*β

variable (o : Orbit P₀ β U₀)
include o

theorem Orbit.continuous : Continuous (centred U₀ β) :=
  ((o.cont.pow 2).div_const _).sub continuous_const

theorem Orbit.zero : (∫ s in 0..P₀,centred U₀ β s)=0 := by
  have k : Continuous (fun s => U₀ s^2/2) := (o.cont.pow 2).div_const _
  unfold centred
  rw [intervalIntegral.integral_sub (k.intervalIntegrable _ _) intervalIntegrable_const,
    o.mean,intervalIntegral.integral_const,smul_eq_mul,sub_zero,sub_self]

theorem Orbit.periodic : Function.Periodic (prim (centred U₀ β)) P₀ := by
  have k : Function.Periodic (centred U₀ β) P₀ := by
    intro x
    simp only [centred,o.per x]
  intro x
  rw [←sub_eq_zero,←by_prim o.continuous,k.intervalIntegral_add_eq x 0,zero_add,o.zero]

theorem Orbit.winding (k : ℤ) (s : ℝ) :
    prim (centred U₀ β) (s+k*P₀)=prim (centred U₀ β) s :=
  o.periodic.int_mul k s

end Oscillation
end Recovery

end

/-! ## The phase derivative and the normalized length in arclength coordinates -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Oscillation
open Planar
variable {β T P₀ : ℝ} {U₀ : ℝ → ℝ}

/-- The radius r represents √S. U₀ and p/S are evaluated along the lifted
oscillator phase. y is the bending coordinate, of period one. -/
structure Wave (T ε C β : ℝ) (f g : ℝ → ℝ) where
  period : ℝ
  U : ℝ → ℝ
  orbit : Orbit period β U
  len : 0<T
  length : T≤C
  ep : 0<ε
  bound : 1≤C
  r : ℝ → ℝ
  φ : ℝ → ℝ
  w : ℝ → ℝ
  F : ℝ → ℝ
  y : ℝ → ℝ
  mass : ℝ
  bend : 0<mass
  cf : Continuous f
  cg : Continuous g
  pf : Periodic f
  pg : Periodic g
  cw : Continuous w
  force : Continuous F
  pos : ∀ x,0<r x
  lower : ∀ x,1/r x≤C
  mark : ∀ x,|U (φ x)|≤C
  ang : ∀ x,|w x|≤C
  angle : ∀ x,|centred U β (φ x)|≤C
  primitive : ∀ x,|prim (centred U β) (φ x)|≤C
  loop : r T=r 0
  turn : ∃ k : ℤ,φ T=φ 0+k*period
  shift : y T=y 0+1
  ratio : ∀ x, Phase.Time.radius (f (y x)) (g (y x))=mass/r x^2
  phase : ∀ x,HasDerivAt φ (r x/ε-U (φ x)*F x/(2*r x^2)) x
  radial : ∀ x,HasDerivAt r (w x*F x/(2*r x)) x
  coord : ∀ x,HasDerivAt y ((r x^2*(U (φ x)^2/2)+ε^2)/mass) x

namespace Wave
variable (z₁ : Wave T ε C β f g)

def profile (x) := z₁.U (z₁.φ x)^2/2+ε^2/z₁.r x^2
def term (x) := ε*prim (centred z₁.U β) (z₁.φ x)/z₁.r x
def coef (x) :=
  (centred z₁.U β (z₁.φ x)*z₁.U (z₁.φ x)+
    prim (centred z₁.U β) (z₁.φ x)*z₁.w x)/(2*z₁.r x^3)
def offset (x) := ε*z₁.coef x*z₁.F x+ε^2/z₁.r x^2

theorem cr : Continuous z₁.r := continuous_iff_continuousAt.mpr fun _ => (z₁.radial _).continuousAt
theorem cφ : Continuous z₁.φ := continuous_iff_continuousAt.mpr fun _ => (z₁.phase _).continuousAt
theorem cU : Continuous (fun x => z₁.U (z₁.φ x)) := z₁.orbit.cont.comp z₁.cφ
theorem cm : Continuous z₁.profile := ((z₁.cU.pow 2).div_const _).add
  (continuous_const.div (z₁.cr.pow 2) (fun x => (sq_pos_of_pos (z₁.pos x)).ne'))

theorem ccoef : Continuous z₁.coef :=
  (((z₁.orbit.continuous.comp z₁.cφ).mul z₁.cU).add
    (((prim_cont z₁.orbit.continuous).comp z₁.cφ).mul z₁.cw)).div
    (continuous_const.mul (z₁.cr.pow 3))
    (fun x => (mul_pos (by norm_num) (pow_pos (z₁.pos x) 3)).ne')

theorem coff : Continuous z₁.offset := ((continuous_const.mul z₁.ccoef).mul z₁.force).add
  (continuous_const.div (z₁.cr.pow 2) (fun x => (sq_pos_of_pos (z₁.pos x)).ne'))

theorem term_diff (x) : HasDerivAt z₁.term (z₁.profile x-β-z₁.offset x) x := by
  have l := (prime z₁.orbit.continuous (z₁.φ x)).comp x (z₁.phase x)
  apply ((l.const_mul ε).fun_div (z₁.radial x) (z₁.pos x).ne').congr_deriv
  have k := z₁.pos x
  have p := z₁.ep
  simp only [Function.comp_apply,offset,coef,profile,centred]
  field_simp
  ring

theorem term_loop : z₁.term T=z₁.term 0 := by
  obtain ⟨k,l⟩ := z₁.turn
  simp only [term,l,z₁.loop,z₁.orbit.winding k]

end Wave

end Oscillation
end Recovery

end

/-! ## Transfer of the length integral from bending coordinate to arclength -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Oscillation
open Planar
variable {β T P₀ : ℝ} {U₀ : ℝ → ℝ}
namespace Wave
variable (z₁ : Wave T ε C β f g)

theorem profile_integral : (∫ x in 0..T,z₁.profile x)=total (rad f g) := by
  let r (x) := (z₁.r x^2*(z₁.U (z₁.φ x)^2/2)+ε^2)/z₁.mass
  have c : Continuous r :=
    (((z₁.cr.pow 2).mul ((z₁.cU.pow 2).div_const _)).add continuous_const).div_const _
  have s : Continuous (rad f g) := ((z₁.cf.pow 2).add (z₁.cg.pow 2)).sqrt
  have u : Periodic (rad f g) := by
    intro x
    simp only [rad,z₁.pf x,z₁.pg x]
  have h : z₁.profile=fun x => (rad f g ∘ z₁.y) x*r x := by
    funext x
    simp only [Function.comp_apply,profile,rad,z₁.ratio x,r]
    have m₁ := z₁.bend
    have m₂ := z₁.pos x
    field_simp
  rw [h,intervalIntegral.integral_comp_mul_deriv (fun x _ => z₁.coord x) c.continuousOn s,
    z₁.shift]
  simpa only [zero_add,total] using
    (show Function.Periodic (rad f g) 1 from u).intervalIntegral_add_eq (z₁.y 0) 0

theorem offset_integral :
    total (rad f g)-β*T=(∫ s in 0..T,z₁.offset s) := by
  have j : Continuous (fun x => z₁.profile x-β) := z₁.cm.sub continuous_const
  have k : Continuous (fun x => z₁.profile x-β-z₁.offset x) := j.sub z₁.coff
  have r := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => z₁.term_diff s) (k.intervalIntegrable 0 T (μ:=volume))
  rw [z₁.term_loop,sub_self,
    intervalIntegral.integral_sub (j.intervalIntegrable _ _) (z₁.coff.intervalIntegrable _ _),
    intervalIntegral.integral_sub (z₁.cm.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,z₁.profile_integral] at r
  linarith only [r]

theorem coef_bound (x) : |z₁.coef x|≤C^5 := by
  have p := z₁.pos x
  have u := zero_lt_one.trans_le z₁.bound
  have z (a b : ℝ) (i : |a|≤C) (j : |b|≤C) : |a*b|≤C^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul i j (abs_nonneg _) u.le
  have k : |centred z₁.U β (z₁.φ x)*z₁.U (z₁.φ x)+
      prim (centred z₁.U β) (z₁.φ x)*z₁.w x|≤2*C^2 := by
    rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (z _ _ (z₁.angle x) (z₁.mark x))
      (z _ _ (z₁.primitive x) (z₁.ang x)))
  rw [coef,abs_div,abs_of_pos (by positivity : 0<2*z₁.r x^3)]
  apply (div_le_div_of_nonneg_right k (by positivity)).trans
  rw [show 2*C^2/(2*z₁.r x^3)=C^2*(1/z₁.r x)^3 by field_simp]
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (z₁.lower x) 3) (sq_nonneg C)]

end Wave
end Oscillation
end Recovery

end

/-! ## The scalar length error in terms of instantaneous dissipation -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Oscillation
open Planar
variable {β T P₀ : ℝ} {U₀ : ℝ → ℝ}
namespace Wave
variable (z₁ : Wave T ε C β f g)

theorem offset_bound (x) : |z₁.offset x|≤ε*C^5* |z₁.F x|+C^2*ε^2 := by
  have p := z₁.pos x
  have q := z₁.ep
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul,abs_mul,abs_of_pos q]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (z₁.coef_bound x) q.le)
      (abs_nonneg _)
  rw [abs_of_nonneg (by positivity : 0≤ε^2/z₁.r x^2),
    show ε^2/z₁.r x^2=(1/z₁.r x)^2*ε^2 by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (z₁.lower x) 2) (sq_nonneg _)

theorem force_integral (d₁ : (∫ x in 0..T,z₁.F x^2)=d) :
    (∫ x in 0..T,|z₁.F x|)^2 ≤ C*d := by
  have p := z₁.len
  have r := avg_square p zero_lt_one z₁.force.abs (continuous_const (y:=1))
    (show Continuous (fun y => z₁.F y^2) from z₁.force.pow 2)
    (fun _ => zero_le_one) (fun _ => sq_nonneg _) (fun _ => by simp) (avg_const p 1 0).le
  simp only [avg,zero_add,one_mul,d₁] at r
  have n : 0≤d := d₁ ▸ intervalIntegral.integral_nonneg p.le (fun _ _ => sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right z₁.length n)
  field_simp at r
  linarith only [r]

theorem length_estimate (d₁ : (∫ x in 0..T,z₁.F x^2)=d) :
    |β*T-total (rad f g)|≤C^5*√(C*(ε^2*d))+C^3*ε^2 := by
  have p := z₁.len
  have e := z₁.ep
  have c := zero_lt_one.trans_le z₁.bound
  rw [abs_sub_comm,z₁.offset_integral]
  have v : |∫ y in 0..T,z₁.offset y|≤∫ y in 0..T,|z₁.offset y| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (μ:=volume) (f:=z₁.offset) p.le
  have h : Continuous (fun s => ε*C^5* |z₁.F s|) := continuous_const.mul z₁.force.abs
  have k : Continuous (fun s => ε*C^5* |z₁.F s|+C^2*ε^2) := h.add continuous_const
  have j := intervalIntegral.integral_mono_on p.le (z₁.coff.abs.intervalIntegrable _ _ (μ:=volume))
    (k.intervalIntegrable _ _) (fun s _ => z₁.offset_bound s)
  rw [intervalIntegral.integral_add (h.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at j
  have x := (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
    (Real.sqrt_le_sqrt (z₁.force_integral d₁)))
  rw [show C*(ε^2*d)=ε^2*(C*d) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq e.le]
  linarith only [v,j,mul_le_mul_of_nonneg_left x (show 0≤ε*C^5 by positivity),
    mul_le_mul_of_nonneg_right z₁.length (show 0≤C^2*ε^2 by positivity)]

end Wave
end Oscillation
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Orbit.winding
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Wave.term_diff
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Wave.term_loop
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Wave.profile_integral
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Wave.offset_integral
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Wave.coef_bound
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Wave.length_estimate
