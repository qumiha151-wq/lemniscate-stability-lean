import LengthGrowth.LongChords.EndpointPhase

/-! # The bending coordinate and the mean-zero gauge in material variables -/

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

structure Density (P : ℝ) where
  b : ℝ → ℝ
  h : ℝ → ℝ
  period : 0<P
  cb : Continuous b
  ch : Continuous h
  positive : ∀ x,0<b x
  loop : Function.Periodic b P
  repeatH : Function.Periodic h P

variable (d₀ : Density P)
namespace Density

def mass := prim d₀.b P
def loss := prim d₀.h P
def code (x) := prim d₀.b x/d₀.mass
def defect (x) := prim d₀.h x-d₀.code x*d₀.loss
def center := (∫ x in 0..P,d₀.defect x*d₀.b x)/d₀.mass
def drift (x) := (d₀.defect x-d₀.center)/d₀.mass

theorem rise : StrictMono (prim d₀.b) := strictMono_of_hasDerivAt_pos (prime d₀.cb) d₀.positive

theorem mp : 0<d₀.mass := by
  have i := d₀.rise d₀.period
  rw [show prim d₀.b 0=0 by simp [prim]] at i
  exact i

theorem slope (x) : HasDerivAt d₀.code (d₀.b x/d₀.mass) x :=
  (prime d₀.cb x).div_const _

theorem cc : Continuous d₀.code := continuous_iff_continuousAt.mpr fun x => (d₀.slope x).continuousAt

theorem jump (e : Continuous f) (p : Function.Periodic f P) (x) :
    prim f (x+P)=prim f x+prim f P := by
  have r := p.intervalIntegral_add_eq x 0
  rw [zero_add,by_prim e] at r
  exact sub_eq_iff_eq_add'.mp r

theorem one (x) : d₀.code (x+P)=d₀.code x+1 := by
  rw [code,jump d₀.cb d₀.loop,add_div,←mass,div_self d₀.mp.ne'];rfl

theorem defect_loop : Function.Periodic d₀.defect P := by
  intro x
  rw [defect,defect,jump d₀.ch d₀.repeatH,d₀.one,←loss]
  ring

theorem cdefect : Continuous d₀.defect :=
  (prim_cont d₀.ch).sub (d₀.cc.mul continuous_const)

theorem loop_drift : Function.Periodic d₀.drift P := by
  intro x
  rw [drift,drift,d₀.defect_loop x]

theorem cdrift : Continuous d₀.drift :=
  (d₀.cdefect.sub continuous_const).div_const _

end Density

end Label
end Material
end Recovery

end

/-! ## The arbitrary seam and its inverse material lift -/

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

variable (d₀ : Density P)

namespace Density

def arc : ℝ ≃o ℝ := by
  have j := d₀.cb.intervalIntegrable 0 P (μ:=volume)
  have a := d₀.loop.tendsto_atTop_intervalIntegral_of_pos' j d₀.positive d₀.period
  have b := d₀.loop.tendsto_atBot_intervalIntegral_of_pos' j d₀.positive d₀.period
  exact d₀.rise.orderIsoOfSurjective (prim d₀.b) ((prim_cont d₀.cb).surjective a b)

def param (ξ y) := d₀.arc.symm (d₀.mass*(y-ξ))

def jac (ξ y) := d₀.mass/d₀.b (d₀.param ξ y)

def pull (ξ) (f : ℝ → ℝ) (y) := f (d₀.param ξ y)

theorem left (ξ x) : d₀.param ξ (d₀.code x+ξ)=x := by
  rw [param,code,add_sub_cancel_right,mul_div_cancel₀ _ d₀.mp.ne']
  exact d₀.arc.symm_apply_apply x

theorem right (ξ y) : d₀.code (d₀.param ξ y)+ξ=y := by
  have h : prim d₀.b (d₀.param ξ y)=d₀.mass*(y-ξ) := d₀.arc.apply_symm_apply _
  rw [code,h,mul_div_cancel_left₀ _ d₀.mp.ne',sub_add_cancel]

theorem code_injective : Function.Injective d₀.code :=
  (strictMono_of_hasDerivAt_pos d₀.slope (fun x => div_pos (d₀.positive x) d₀.mp)).injective

theorem shift (ξ y) : d₀.param ξ (y+1)=d₀.param ξ y+P := by
  apply d₀.code_injective
  rw [d₀.one]
  linarith only [d₀.right ξ y,d₀.right ξ (y+1)]

theorem cp (ξ) : Continuous (d₀.param ξ) :=
  d₀.arc.symm.continuous.comp (continuous_const.mul (continuous_id'.sub continuous_const))

theorem cj (ξ) : Continuous (d₀.jac ξ) :=
  continuous_const.div (d₀.cb.comp (d₀.cp ξ)) (fun _ => (d₀.positive _).ne')

theorem jp (ξ y) : 0<d₀.jac ξ y := div_pos d₀.mp (d₀.positive _)

theorem dp (ξ y) : HasDerivAt (d₀.param ξ) (d₀.jac ξ y) y := by
  have v := (d₀.slope (d₀.param ξ y)).add_const ξ
  rw [jac,←inv_div]
  exact HasDerivAt.of_local_left_inverse (d₀.cp ξ).continuousAt v
    (div_pos (d₀.positive _) d₀.mp).ne' (Eventually.of_forall (d₀.right ξ))

theorem cj_loop (ξ) : Periodic (d₀.jac ξ) := by
  intro x
  rw [jac,jac,d₀.shift,d₀.loop _]

theorem periodic (ξ) (a : Function.Periodic f P) : Periodic (d₀.pull ξ f) := by
  intro x
  rw [pull,pull,d₀.shift,a]

end Density

end Label
end Material
end Recovery

end

/-! ## Change of variables and the mean-zero transport gauge -/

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

variable (d₀ : Density P)

namespace Density

theorem pull_total (ξ) (i : Continuous f) (l : Function.Periodic f P) :
    total (fun y => d₀.pull ξ f y*d₀.jac ξ y)=prim f P := by
  have v := intervalIntegral.integral_comp_mul_deriv (a:=(0:ℝ)) (b:=1)
    (fun x _ => d₀.dp ξ x) (d₀.cj ξ).continuousOn i
  have h := l.intervalIntegral_add_eq (d₀.param ξ 0) 0
  rw [zero_add] at h
  have r := d₀.shift ξ 0
  rw [zero_add] at r
  rw [r,h] at v
  exact v

theorem pulled (ξ) (i : Continuous f) (l : Function.Periodic f P) :
    total (d₀.pull ξ f)=(∫ x in 0..P,f x*d₀.b x)/d₀.mass := by
  have r : Function.Periodic (fun x => f x*d₀.b x/d₀.mass) P :=
    fun x => by simp only [l x,d₀.loop x]
  have v := d₀.pull_total ξ ((i.mul d₀.cb).div_const d₀.mass) r
  simp only [prim,Pi.mul_apply,intervalIntegral.integral_div] at v
  rw [←v]
  congr 1
  funext y
  simp only [pull,jac]
  have p := d₀.mp
  have q := d₀.positive (d₀.param ξ y)
  field_simp

theorem zero (ξ) : total (d₀.pull ξ d₀.drift)=0 := by
  rw [d₀.pulled ξ d₀.cdrift d₀.loop_drift]
  have e (x) : d₀.drift x*d₀.b x=
      (d₀.defect x*d₀.b x-d₀.center*d₀.b x)/d₀.mass := by unfold drift; ring
  have a : Continuous (fun x => d₀.defect x*d₀.b x) := d₀.cdefect.mul d₀.cb
  have b : Continuous (fun x => d₀.center*d₀.b x) := continuous_const.mul d₀.cb
  simp only [e]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    (a.intervalIntegrable _ _) (b.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    show (∫ x in 0..P,d₀.b x)=d₀.mass from rfl,center,div_mul_cancel₀ _ d₀.mp.ne',
    sub_self,zero_div,zero_div]

theorem flux (ξ y) : HasDerivAt (d₀.pull ξ d₀.drift)
    ((d₀.pull ξ d₀.h y*d₀.jac ξ y-d₀.loss)/d₀.mass) y := by
  have j (x) : HasDerivAt d₀.drift
      ((d₀.h x-d₀.b x/d₀.mass*d₀.loss)/d₀.mass) x :=
    (((prime d₀.ch x).sub ((d₀.slope x).mul_const d₀.loss)).sub_const d₀.center).div_const _
  convert! (j _).comp y (d₀.dp ξ y) using 1
  unfold pull jac
  have p := d₀.mp
  have q := d₀.positive (d₀.param ξ y)
  field_simp

end Density

end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Density.mp
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Density.one
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Density.defect_loop
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Density.left
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Density.right
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Density.shift
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Density.dp
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Density.pull_total
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Density.zero
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Density.flux
