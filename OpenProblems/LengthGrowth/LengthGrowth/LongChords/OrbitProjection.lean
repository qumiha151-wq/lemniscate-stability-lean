import LengthGrowth.LongChords.MarkedLimit

/-! # Full orbit projection, integrated residual and comparison of squares -/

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

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}
open Frenet Dissipation.Gradient Oscillation.Rotor Planar
open ForceTest (Mark)
variable {R₀ W₁ W₂ : ℝ → ℝ}
  {δ : ℝ} {e₁ m₂ : ℕ → ℝ} {w v₂ : ∀ n,Axis c K (e₁ n) (m₂ n)}

namespace Marks



variable {G : TestFn} {H₄ H₅ : PhasePoint → ℝ}

theorem center_avg {H : ℝ → ℝ → ℝ} (d : Modes.Centered H) :
    (∫ t in 0..Oscillation.Rotor.period,H (orbit t) (Oscillation.Rotor.momentum t))=0 := by
  have i : Continuous (fun t => H (orbit t) (Oscillation.Rotor.momentum t)) := d.ct.comp point_ct
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => d.primitive t) (i.intervalIntegrable _ _)]
  exact sub_eq_zero.mpr (by simpa only [zero_add] using d.loop 0)

theorem quadratic_avg (a b : ℝ) :
    avg (fun z => (a*z.2+b*(z.1^2/2))^2)=(2*a^2+b^2)/3 := by
  let P₀ := Oscillation.Rotor.period
  let R (t : ℝ) := Modes.even (orbit t) (Oscillation.Rotor.momentum t)
  let S (t : ℝ) := Modes.mixed (orbit t) (Oscillation.Rotor.momentum t)
  have i : Continuous R := Modes.square.ct.comp point_ct
  have j : Continuous S := Modes.cross.ct.comp point_ct
  let A := (2*a^2+b^2)/3
  let B := b^2-a^2
  let C := 2*a*b
  have k : (fun t => (a*(point t).2+b*((point t).1^2/2))^2)=
      fun t => A+(B*R t+C*S t) := by
    funext t
    simp only [A,B,C,R,S,point,Modes.even,Modes.mixed]
    linear_combination (a^2)*level t
  have u : (∫ t in 0..P₀,R t)=0 := center_avg Modes.square
  have v : (∫ t in 0..P₀,S t)=0 := center_avg Modes.cross
  have r : IntervalIntegrable (fun t => B*R t) volume 0 P₀ := (i.intervalIntegrable _ _).const_mul _
  have s : IntervalIntegrable (fun t => C*S t) volume 0 P₀ := (j.intervalIntegrable _ _).const_mul _
  change (∫ t in 0..P₀,(a*(point t).2+b*((point t).1^2/2))^2)/P₀=A
  rw [k,intervalIntegral.integral_add intervalIntegrable_const (r.add s),
    intervalIntegral.integral_add r s,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,u,v,intervalIntegral.integral_const,smul_eq_mul,sub_zero,
    mul_zero,mul_zero,zero_add,add_zero,mul_comm,mul_div_cancel_right₀ _ length.ne']

def response (f g : ℝ → ℝ) (x : ℝ) (z : Mark) :=
  f x*(-z.2.2.im)+g x*z.2.2.re

theorem response_ct (a : Continuous f) (b : Continuous g) :
    Continuous (Function.uncurry (response f g)) :=
  ((a.comp continuous_fst).mul (Complex.continuous_im.comp continuous_snd.snd.snd).neg).add
    ((b.comp continuous_fst).mul (Complex.continuous_re.comp continuous_snd.snd.snd))

theorem response_normal (u₁ : Batch ps c C) (q : Probe) (n t x) :
    response q.left q.right x (stamped u₁ n (trim t) x)=q.read u₁ n t x := by
  let a := movingFrame u₁ first n t
  let b := movingFrame u₁ second n t
  have p : a.Aligned b := frame_aligned u₁ n _ (trim_mem t)
  rw [stamp_frame]
  change q.left x*(- -n1 (a.direction x) (b.direction x) (phaseAt a x))+
     q.right x*n2 (a.direction x) (b.direction x) (phaseAt a x)=_
  rw [neg_neg,(normals p x).1,(normals p x).2]
  rfl

theorem response_avg (R₀ W₁ W₂ f g : ℝ → ℝ) (m x : ℝ) :
    avg (fun z => response f g x (kernel R₀ W₁ W₂ x z)^2)*density m R₀ x =
      normalForm m R₀ W₁ W₂ f g x := by
  let a := parallelPart R₀ W₁ W₂ f g x
  let b := transversePart R₀ W₁ W₂ f g x
  have r (z) : response f g x (kernel R₀ W₁ W₂ x z)=a*z.2+b*(z.1^2/2) := by
    simp only [response,kernel,tag,n1,n2,a,b,parallelPart,transversePart,neg_neg]
    ring
  simp_rw [r]
  rw [quadratic_avg]
  change _=density m R₀ x/3*(2*a^2+b^2)
  ring

end Marks

end Balance
end Material
end Recovery

end

/-! ## Exact square completion in the limiting orbit law -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}
open Frenet Dissipation.Gradient Oscillation.Rotor Planar
open ForceTest (Mark)
variable {R₀ W₁ W₂ : ℝ → ℝ}
  {δ : ℝ} {e₁ m₂ : ℕ → ℝ} {w v₂ : ∀ n,Axis c K (e₁ n) (m₂ n)}

namespace Marks



variable {G : TestFn} {H₄ H₅ : PhasePoint → ℝ}

theorem diagonal_exact {x y u v d f g : ℝ} (p : 0<d) (n : x^2+y^2=1) :
    let a := u*x+v*y
    let b := v*x-u*y
    let f₀ := (a*(3/(2*d)))*x-(b*(3/d))*y
    let g₀ := (a*(3/(2*d)))*y+(b*(3/d))*x
    d/3*(2*((f₀-f)*x+(g₀-g)*y)^2+((g₀-g)*x-(f₀-f)*y)^2) =
      1/d*((3/2)*a^2+3*b^2) -
      (2*(f*u+g*v)-d/3*(2*(f*x+g*y)^2+(g*x-f*y)^2)) := by
  intro a b f₀ g₀
  have w : f*u+g*v=(f*x+g*y)*a+(g*x-f*y)*b := by
    unfold a b
    linear_combination -(f*u+g*v)*n
  have l : (f₀-f)*x+(g₀-g)*y=a*(3/(2*d))-(f*x+g*y) := by
    unfold f₀ g₀
    linear_combination (a*(3/(2*d)))*n
  have r : (g₀-g)*x-(f₀-f)*y=b*(3/d)-(g*x-f*y) := by
    unfold f₀ g₀
    linear_combination (b*(3/d))*n
  rw [w,l,r]
  field_simp
  ring

def optimum (m : ℝ) (R₀ W₁ W₂ : ℝ → ℝ) :=
  response (opt1 m R₀ W₁ W₂) (opt2 m R₀ W₁ W₂)

def residual (m : ℝ) (R₀ W₁ W₂ : ℝ → ℝ) (q : Probe) (x : ℝ) :=
  avg (fun z => (optimum m R₀ W₁ W₂ x (kernel R₀ W₁ W₂ x z) -
    response q.left q.right x (kernel R₀ W₁ W₂ x z))^2)*density m R₀ x

theorem residual_eq (d : Sharp m α R₀ W₁ W₂ L₁) (q : Probe) (x : ℝ) :
    residual m R₀ W₁ W₂ q x = squareCost m R₀ W₁ W₂ x -
      output m R₀ W₁ W₂ q.left q.right (fun _ => 1) x := by
  have u (z) : optimum m R₀ W₁ W₂ x z - response q.left q.right x z =
      response (opt1 m R₀ W₁ W₂-q.left) (opt2 m R₀ W₁ W₂-q.right) x z := by
    simp only [optimum,response,Pi.sub_apply]
    ring
  simp only [residual,u,response_avg,output,one_mul]
  exact diagonal_exact (u:=deriv W₁ x) (v:=deriv W₂ x) (f:=q.left x) (g:=q.right x)
    (density_pos d.data x) (unit d.data d.root_eq x)

theorem residual_integral (d : Sharp m α R₀ W₁ W₂ L₁) (q : Probe) :
    Integrable (residual m R₀ W₁ W₂ q) clockVol ∧
      (∫ x,residual m R₀ W₁ W₂ q x ∂clockVol) =
        pair (fun _ => 1) (squareCost m R₀ W₁ W₂) - q.score m R₀ W₁ W₂ := by
  obtain ⟨i,r⟩ := work_integral d.data d.first d.second q.hl q.hr (q:=fun _ => 1) contDiff_const
  have u := funext (residual_eq d q)
  rw [u,pair_const,one_mul,Probe.score,←r,integral_one,integral_one]
  exact ⟨d.integrable.1.sub i.1,integral_sub d.integrable.1 i.1⟩

end Marks

end Balance
end Material
end Recovery

end

/-! ## Two-sided comparison of squared deviations -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}
open Frenet Dissipation.Gradient Oscillation.Rotor Planar
open ForceTest (Mark)
variable {R₀ W₁ W₂ : ℝ → ℝ}
  {δ : ℝ} {e₁ m₂ : ℕ → ℝ} {w v₂ : ∀ n,Axis c K (e₁ n) (m₂ n)}

namespace Marks



variable {G : TestFn} {H₄ H₅ : PhasePoint → ℝ}

structure Compare (x y z : ℝ) : Prop where
  left : 0≤x
  right : 0≤y
  gap : 0≤z
  upper : ∀ r : ℝ,0<r → x≤(1+r)*y+(1+1/r)*z
  lower : ∀ r : ℝ,0<r → y≤(1+r)*x+(1+1/r)*z

namespace Compare

theorem pointwise (u v w : ℝ) : Compare ((u-w)^2) ((v-w)^2) ((u-v)^2) := by
  refine ⟨sq_nonneg _,sq_nonneg _,sq_nonneg _,?_,?_⟩
  · intro r h
    field_simp
    linarith only [sq_nonneg (r*(v-w)-(u-v))]
  intro r h
  field_simp
  linarith only [sq_nonneg (r*(u-w)+(u-v))]

theorem mul (u : Compare x y z) (h : 0≤a) : Compare (x*a) (y*a) (z*a) := by
  refine ⟨mul_nonneg u.left h,mul_nonneg u.right h,mul_nonneg u.gap h,?_,?_⟩
  · intro r i
    simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right (u.upper r i) h
  intro r i
  simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right (u.lower r i) h

theorem scale (u : Compare x y z) (h : 0≤a) : Compare (a*x) (a*y) (a*z) := by
  rw [mul_comm a,mul_comm a,mul_comm a]
  exact u.mul h

theorem enlarge (u : Compare x y z) (h : z≤a) : Compare x y a := by
  refine ⟨u.left,u.right,u.gap.trans h,?_,?_⟩
  · intro r i
    exact (u.upper _ i).trans (add_le_add_right (mul_le_mul_of_nonneg_left h (by positivity)) _)
  intro r i
  exact (u.lower _ i).trans (add_le_add_right (mul_le_mul_of_nonneg_left h (by positivity)) _)

theorem integrate {μ : Measure ℝ} (a : Integrable f μ) (b : Integrable g μ)
    (d : Integrable q μ) (h : ∀ x,Compare (f x) (g x) (q x)) :
    Compare (∫ x,f x ∂μ) (∫ x,g x ∂μ) (∫ x,q x ∂μ) := by
  refine ⟨integral_nonneg (fun x => (h x).left),integral_nonneg (fun x => (h x).right),
    integral_nonneg (fun x => (h x).gap),?_,?_⟩
  · intro r i
    rw [←integral_const_mul,←integral_const_mul,
      ←integral_add (b.const_mul (1+r)) (d.const_mul (1+1/r))]
    exact integral_mono a ((b.const_mul _).add (d.const_mul _)) (fun x => (h x).upper _ i)
  intro r i
  rw [←integral_const_mul,←integral_const_mul,
    ←integral_add (a.const_mul (1+r)) (d.const_mul (1+1/r))]
  exact integral_mono b ((a.const_mul _).add (d.const_mul _)) (fun x => (h x).lower _ i)

theorem orbit_avg {H₆ : PhasePoint → ℝ} (a : Continuous H₄) (b : Continuous H₅)
    (c : Continuous H₆) :
    Compare (avg (fun z => (H₄ z-H₆ z)^2)) (avg (fun z => (H₅ z-H₆ z)^2))
      (avg (fun z => (H₄ z-H₅ z)^2)) := by
  let P₀ := Oscillation.Rotor.period
  have j : 0<P₀ := length
  unfold avg
  simp only [intervalIntegral.integral_of_le length.le,div_eq_mul_inv]
  apply mul _ (inv_nonneg.mpr j.le)
  apply integrate
  · exact ((((a.sub c).pow 2).comp point_ct).intervalIntegrable 0 P₀).1
  · exact ((((b.sub c).pow 2).comp point_ct).intervalIntegrable 0 P₀).1
  · exact ((((a.sub b).pow 2).comp point_ct).intervalIntegrable 0 P₀).1
  exact fun t => pointwise _ _ _

end Compare

end Marks

end Balance
end Material
end Recovery

end

/-! ## The limiting square error is controlled by the exact duality gap -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}
open Frenet Dissipation.Gradient Oscillation.Rotor Planar
open ForceTest (Mark)
variable {R₀ W₁ W₂ : ℝ → ℝ}
  {δ : ℝ} {e₁ m₂ : ℕ → ℝ} {w v₂ : ∀ n,Axis c K (e₁ n) (m₂ n)}

namespace Marks



variable {G : TestFn} {H₄ H₅ : PhasePoint → ℝ}

theorem kernel_ct (a : Data m R₀ W₁ W₂) :
    Continuous (Function.uncurry (kernel R₀ W₁ W₂)) := by
  have d := directions a
  have i := (continuous_fst.prodMk continuous_snd :
    Continuous (fun v : ℝ × PhasePoint => (v.1,v.2)))
  let F : Input → Mark := fun v => tag v.2.1 v.2.2.1 v.2.2.2 v.1.2
  have k : Continuous F := by
    simp only [F,tag,n1,n2,Complex.mk_eq_add_mul_I]
    fun_prop
  exact k.comp (i.prodMk ((a.root.comp continuous_fst).prodMk
    ((d.1.comp continuous_fst).prodMk (d.2.comp continuous_fst))))

def deviationAt (R₀ W₁ W₂ : ℝ → ℝ) (G : TestFn) (t x a b : ℝ) :=
  avg (fun z => let y := kernel R₀ W₁ W₂ x z
                (a*(-y.2.2.im)+b*y.2.2.re-G (t,x,y))^2)

def localSquare (m : ℝ) (R₀ W₁ W₂ : ℝ → ℝ) (G : TestFn) (t : ℝ) (f g : ℝ → ℝ) (x : ℝ) :=
  deviationAt R₀ W₁ W₂ G t x (f x) (g x)*density m R₀ x

theorem deviation_ct (d : Data m R₀ W₁ W₂) (h : Continuous G) (t : ℝ) :
    Continuous (fun v : ℝ × ℝ × ℝ => deviationAt R₀ W₁ W₂ G t v.1 v.2.1 v.2.2) := by
  let Y (v : (ℝ × ℝ × ℝ) × ℝ) := kernel R₀ W₁ W₂ v.1.1 (point v.2)
  have a : Continuous Y := (kernel_ct d).comp
    (continuous_fst.fst.prodMk (point_ct.comp continuous_snd))
  have b : Continuous (fun v : (ℝ × ℝ × ℝ) × ℝ =>
      (v.1.2.1*(-(Y v).2.2.im)+v.1.2.2*(Y v).2.2.re-G (t,v.1.1,Y v))^2) :=
    (((continuous_fst.snd.fst.mul (Complex.continuous_im.comp a.snd.snd).neg).add
      (continuous_fst.snd.snd.mul (Complex.continuous_re.comp a.snd.snd))).sub
        (h.comp (continuous_const.prodMk (continuous_fst.fst.prodMk a)))).pow 2
  have e := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun (v : ℝ × ℝ × ℝ) (r : ℝ) =>
      (v.2.1*(-(Y (v,r)).2.2.im)+v.2.2*(Y (v,r)).2.2.re-G (t,v.1,Y (v,r)))^2)
      b 0 Oscillation.Rotor.period
  exact e.div_const _

def optimalSquare (m : ℝ) (R₀ W₁ W₂ : ℝ → ℝ) (G : TestFn) (t : ℝ) :=
  localSquare m R₀ W₁ W₂ G t (opt1 m R₀ W₁ W₂) (opt2 m R₀ W₁ W₂)

def trialSquare (m : ℝ) (R₀ W₁ W₂ : ℝ → ℝ) (G : TestFn) (t : ℝ) (q : Probe) :=
  localSquare m R₀ W₁ W₂ G t q.left q.right

theorem local_compare (d : Data m R₀ W₁ W₂) (h : Continuous G) (t : ℝ) (q : Probe) (x) :
    Compare (optimalSquare m R₀ W₁ W₂ G t x) (trialSquare m R₀ W₁ W₂ G t q x)
      (residual m R₀ W₁ W₂ q x) := by
  have k : Continuous (kernel R₀ W₁ W₂ x) :=
    (kernel_ct d).comp (continuous_const.prodMk continuous_id)
  have r (f g : ℝ → ℝ) : Continuous (fun z => response f g x (kernel R₀ W₁ W₂ x z)) :=
    (continuous_const.mul (Complex.continuous_im.comp k.snd.snd).neg).add
      (continuous_const.mul (Complex.continuous_re.comp k.snd.snd))
  exact (Compare.orbit_avg (r (opt1 m R₀ W₁ W₂) (opt2 m R₀ W₁ W₂))
    (r q.left q.right) (h.comp (continuous_const.prodMk (continuous_const.prodMk k)))).mul
      (density_pos d x).le

theorem slice_compare (d : Sharp m α R₀ W₁ W₂ L₁) (h : Continuous G) (t : ℝ) (q : Probe) :
    Compare (∫ x,optimalSquare m R₀ W₁ W₂ G t x ∂clockVol)
      (∫ x,trialSquare m R₀ W₁ W₂ G t q x ∂clockVol)
      (pair (fun _ => 1) (squareCost m R₀ W₁ W₂) - q.score m R₀ W₁ W₂) := by
  have a := deviation_ct d.data h t
  have l : Continuous (trialSquare m R₀ W₁ W₂ G t q) :=
    (a.comp (continuous_id.prodMk (q.hl.continuous.prodMk q.hr.continuous))).mul (density_ct d.data)
  have i : Integrable (trialSquare m R₀ W₁ W₂ G t q) clockVol := (l.intervalIntegrable 0 1).1
  obtain ⟨j,e⟩ := residual_integral d q
  have b := local_compare d.data h t q
  rw [←e]
  apply Compare.integrate _ i j b
  obtain ⟨u,v,_⟩ := admissible d.data d.first d.second
  have r : AEMeasurable (optimalSquare m R₀ W₁ W₂ G t) clockVol :=
    (a.measurable.comp_aemeasurable (aemeasurable_id.prodMk
      (u.1.1.aemeasurable.prodMk v.1.1.aemeasurable))).mul (density_ct d.data).aemeasurable
  apply ((i.const_mul (1+1:ℝ)).add (j.const_mul (1+1/1:ℝ))).mono' r.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (b x).left]
  exact (b x).upper 1 zero_lt_one

end Marks

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.response_normal
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.response_avg
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.residual_integral
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.Compare.integrate
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.Compare.orbit_avg
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.slice_compare
