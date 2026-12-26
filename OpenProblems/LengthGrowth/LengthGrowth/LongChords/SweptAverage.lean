import LengthGrowth.LongChords.ChordWork

/-! # Differentiation of the moving double average -/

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
namespace Evolution
variable {F U : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {I : Set ℝ}

theorem endpoint {v₀ : ℝ} (j : Continuous (Function.uncurry F)) (k : Continuous (Function.uncurry U))
    (l : IsOpen I) (e : ∀ t∈I,∀ x,HasDerivAt (fun s => F s x) (U t x) t)
    (i : t∈I) (z : Continuous H) (d : HasDerivAt H v₀ t) :
    HasDerivAt (fun s => prim (F s) (H s)) (prim (U t) (H t)+v₀*F t (H t)) t := by
  let L (s y : ℝ) := F s ((H s-H t)*y+H t)
  let A (s : ℝ) := ∫ y in (0:ℝ)..1,L s y
  have c : Continuous (Function.uncurry L) := j.comp (show Continuous
    (fun p : ℝ × ℝ => (p.1,(H p.1-H t)*p.2+H t)) by fun_prop)
  have n : Continuous A := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    c 0 1
  have y : A t=F t (H t) := by simp [A,L]
  have m := d.tendsto_slope.mul ((n.tendsto t).mono_left (nhdsWithin_le_nhds (s:={t}ᶜ)))
  rw [y] at m
  have r : HasDerivAt (fun s => (H s-H t)*A s) (v₀*F t (H t)) t := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply m.congr'
    filter_upwards with s
    rw [slope_def_field,slope_def_field]
    ring
  have g := hasDerivAt_intervalIntegral_of_continuousOn (F:=F) (D:=U)
    (a:=0) (b:=H t) l j.continuousOn k.continuousOn (fun s i x _ => e s i x) i
  apply (g.fun_add r).congr_of_eventuallyEq
  filter_upwards with s
  have z : Continuous (F s) := j.comp (continuous_const.prodMk continuous_id)
  have q := intervalIntegral.smul_integral_comp_mul_add (F s) (H s-H t) (H t) (a:=0) (b:=1)
  rw [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel] at q
  change prim (F s) (H s)=prim (F s) (H t)+(H s-H t)*A s
  rw [show (H s-H t)*A s=(∫ x in H t..H s,F s x) from q,by_prim z]
  ring

end Evolution
end Recovery

end

/-! ## Two forward averages expressed using three primitive values -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Evolution
variable {F U : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {I : Set ℝ}

def sample (f : ℝ → ℝ) (h : ℝ) := avg h (secant h f)

def differences (f : ℝ → ℝ) (h x : ℝ) :=
  prim f (x+h+h)-2*prim f (x+h)+prim f x

theorem sample_eq (j : Continuous f) (h x : ℝ) :
    sample f h x=differences f h x/h^2 := by
  rw [sample,Frame.average_secant j]
  simp only [secant,avg,by_prim j,differences]
  ring

theorem xy (j : Continuous (Function.uncurry F)) (s) : Continuous (F s) :=
  j.comp (continuous_const.prodMk continuous_id)

theorem differences_deriv (j : Continuous (Function.uncurry F))
    (k : Continuous (Function.uncurry U)) (l : IsOpen I)
    (e : ∀ t∈I,∀ x,HasDerivAt (fun s => F s x) (U t x) t)
    (i : t∈I) (z : Continuous H) (d : HasDerivAt H m t) (x : ℝ) :
    HasDerivAt (fun s => differences (F s) (H s) x)
      (differences (U t) (H t) x+2*m*(F t (x+H t+H t)-F t (x+H t))) t := by
  have a := endpoint j k l e i (continuous_const.add z) (d.const_add x)
  have b := endpoint j k l e i ((continuous_const.add z).add z) ((d.const_add x).fun_add d)
  have c := endpoint j k l e i continuous_const (hasDerivAt_const t x)
  apply ((b.fun_sub (a.const_mul 2)).fun_add c).congr_deriv
  simp only [Pi.add_apply,differences]
  ring

theorem sample_deriv (j : Continuous (Function.uncurry F))
    (k : Continuous (Function.uncurry U)) (l : IsOpen I)
    (e : ∀ t∈I,∀ x,HasDerivAt (fun s => F s x) (U t x) t)
    (i : t∈I) (z : Continuous H) (d : HasDerivAt H (1/(2*H t)) t)
    (a : 0<H t) (x : ℝ) :
    HasDerivAt (fun s => sample (F s) (H s) x)
      (sample (U t) (H t) x+(1/(H t)^2)*
        (secant (H t) (F t) (x+H t)-sample (F t) (H t) x)) t := by
  simp only [sample_eq (xy j _),sample_eq (xy k _)]
  apply ((differences_deriv j k l e i z d x).fun_div (d.fun_pow 2)
    (pow_ne_zero _ a.ne')).congr_deriv
  norm_num [secant]
  field_simp
  ring

end Evolution
end Recovery

end

/-! ## Joint continuity of the observations and their derivatives -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Evolution
variable {F U : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {I : Set ℝ}

theorem cont_prim (j : Continuous (Function.uncurry F)) :
    Continuous (fun p : ℝ × ℝ => prim (F p.1) p.2) :=
  intervalIntegral.continuous_parametric_primitive_of_continuous j

theorem cont_sample (j : Continuous (Function.uncurry F)) (z : Continuous H)
    (a : ∀ t∈I,0<H t) :
    ContinuousOn (fun p : ℝ × ℝ => sample (F p.1) (H p.1) p.2) (I ×ˢ uIcc 0 1) := by
  simp only [sample_eq (xy j _),differences]
  apply ContinuousOn.div _ _ (fun x k => (sq_pos_of_pos (a _ k.1)).ne')
  · have c := cont_prim j
    apply Continuous.continuousOn
    apply Continuous.add
    · apply Continuous.sub
      · exact c.comp (show Continuous (fun p : ℝ × ℝ => (p.1,p.2+H p.1+H p.1)) by fun_prop)
      exact continuous_const.mul (c.comp (show Continuous (fun p : ℝ × ℝ =>
        (p.1,p.2+H p.1)) by fun_prop))
    exact c
  fun_prop

def speed (F U : ℝ → ℝ → ℝ) (H : ℝ → ℝ) (t x : ℝ) :=
  sample (U t) (H t) x+(1/(H t)^2)*
    (secant (H t) (F t) (x+H t)-sample (F t) (H t) x)

theorem cont_speed (j : Continuous (Function.uncurry F)) (k : Continuous (Function.uncurry U))
    (z : Continuous H) (a : ∀ t∈I,0<H t) :
    ContinuousOn (fun p : ℝ × ℝ => speed F U H p.1 p.2) (I ×ˢ uIcc 0 1) := by
  have c := j.comp (show Continuous (fun p : ℝ × ℝ => (p.1,p.2+H p.1+H p.1)) by fun_prop)
  have d := j.comp (show Continuous (fun p : ℝ × ℝ => (p.1,p.2+H p.1)) by fun_prop)
  exact (cont_sample k z a).add ((continuousOn_const.div
    ((z.comp continuous_fst).pow 2).continuousOn (fun _ i => (sq_pos_of_pos (a _ i.1)).ne')).mul
    ((((c.sub d).continuousOn).div (z.comp continuous_fst).continuousOn
      (fun _ i => (a _ i.1).ne')).sub (cont_sample j z a)))

end Evolution
end Recovery

end

/-! ## Differentiating the observed squared norm in physical time -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Evolution
variable {F U : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {I : Set ℝ}

def sq (f : ℝ → ℝ) := total (fun s => f s^2)
def observation (F : ℝ → ℝ → ℝ) (H : ℝ → ℝ) (t : ℝ) := sq (sample (F t) (H t))
def work (F U : ℝ → ℝ → ℝ) (H : ℝ → ℝ) (t x : ℝ) :=
  2*sample (F t) (H t) x*speed F U H t x

structure Family (I : Set ℝ) (F U : ℝ → ℝ → ℝ) : Prop where
  joint : Continuous (Function.uncurry F)
  jointU : Continuous (Function.uncurry U)
  domain : IsOpen I
  material : ∀ t∈I,∀ x,HasDerivAt (fun s => F s x) (U t x) t

theorem Family.hasDerivAt (j : Family I F U) (i : t∈I) (z : Continuous H)
    (a : ∀ t∈I,0<H t) (k : ∀ t∈I,HasDerivAt H (1/(2*H t)) t) :
    HasDerivAt (observation F H) (total (work F U H t)) t := by
  have m := cont_sample j.joint z a
  apply hasDerivAt_intervalIntegral_of_continuousOn (a:=0) (b:=1)
    (F:=fun s x => sample (F s) (H s) x^2) (D:=work F U H)
    j.domain (m.pow 2) ((continuousOn_const.mul m).mul (cont_speed j.joint j.jointU z a)) _ i
  intro s b x _
  have r := (sample_deriv j.joint j.jointU j.domain j.material b z (k s b) (a s b) x).fun_pow 2
  simpa only [work,speed,Nat.cast_ofNat,show (2:ℕ)-1=1 by rfl,pow_one] using r

theorem work_frame (w : Frame h ε C d) (f : F t=w.X)
    (g : U t=w.speed) (l : H t=h) : work F U H t=w.moving := by
  funext x
  unfold work speed sample
  rw [f,g,l,Frame.average_secant w.cSpeed]
  change 2*w.P x*(secant h (avg h w.speed) x+1/h^2*(w.Y (x+h)-w.P x))=w.moving x
  unfold Frame.moving Frame.switchTerm Frame.rate
  ring

end Evolution
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Evolution.endpoint
#print axioms LengthGrowth.LongChords.Recovery.Evolution.sample_deriv
#print axioms LengthGrowth.LongChords.Recovery.Evolution.cont_speed
#print axioms LengthGrowth.LongChords.Recovery.Evolution.Family.hasDerivAt
#print axioms LengthGrowth.LongChords.Recovery.Evolution.work_frame
