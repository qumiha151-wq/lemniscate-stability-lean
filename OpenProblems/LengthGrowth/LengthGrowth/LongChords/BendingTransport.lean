import LengthGrowth.LongChords.InverseMotion

/-! # Lifting the material velocity through the moving bending coordinate -/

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

variable {I₁ : Set ℝ}
structure Path (P : ℝ) (I₁ : Set ℝ) where
  atTime : ℝ → Density P
  flux : ℝ → ℝ → ℝ
  jointB : Continuous (Function.uncurry fun t => (atTime t).b)
  jointH : Continuous (Function.uncurry fun t => (atTime t).h)
  jointF : Continuous (Function.uncurry flux)
  periodic : ∀ t,Function.Periodic (flux t) P
  rate : ∀ t∈I₁,∀ x,HasDerivAt (fun r => prim (atTime r).b x)
    (flux t x-flux t 0-prim (atTime t).h x) t

namespace Path
variable (d₁ : Path P I₁)

def motion (t) := ((d₁.atTime t).center+d₁.flux t 0)/(d₁.atTime t).mass
def offset := prim d₁.motion
def forward (t x) := (d₁.atTime t).code x+d₁.offset t
def index (t) := (d₁.atTime t).param (d₁.offset t)
def liftRate (t x) :=
  ((d₁.atTime t).defect x-(d₁.atTime t).center-d₁.flux t x)/(d₁.atTime t).b x

theorem cm : Continuous fun t => (d₁.atTime t).mass :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' d₁.jointB 0 P

theorem cl : Continuous fun t => (d₁.atTime t).loss :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' d₁.jointH 0 P

theorem cc : Continuous (Function.uncurry fun t => (d₁.atTime t).code) :=
  (intervalIntegral.continuous_parametric_primitive_of_continuous (a₀:=0) (μ:=volume)
    d₁.jointB).div (d₁.cm.comp continuous_fst) (fun z => (d₁.atTime z.1).mp.ne')

theorem cd : Continuous (Function.uncurry fun t => (d₁.atTime t).defect) :=
  (intervalIntegral.continuous_parametric_primitive_of_continuous (a₀:=0) (μ:=volume)
    d₁.jointH).sub (d₁.cc.mul (d₁.cl.comp continuous_fst))

theorem center_ct : Continuous fun t => (d₁.atTime t).center :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun t x => (d₁.atTime t).defect x*(d₁.atTime t).b x)
    (d₁.cd.mul d₁.jointB) 0 P (μ:=volume)).div d₁.cm (fun t => (d₁.atTime t).mp.ne')

theorem cmotion : Continuous d₁.motion :=
  (d₁.center_ct.add (d₁.jointF.comp (continuous_id'.prodMk continuous_const))).div
    d₁.cm (fun t => (d₁.atTime t).mp.ne')

theorem left (t x) : d₁.index t (d₁.forward t x)=x :=
  (d₁.atTime t).left _ _
theorem right (t x) : d₁.forward t (d₁.index t x)=x :=
  (d₁.atTime t).right _ _

theorem ci : Continuous (Function.uncurry d₁.index) := by
  apply inverse_joint (F:=d₁.forward) _ _ d₁.right
  · intro t x y k
    let u := d₁.atTime t
    exact add_lt_add_left (strictMono_of_hasDerivAt_pos u.slope
      (fun x => div_pos (u.positive x) u.mp) k) (d₁.offset t)
  · intro x
    exact (d₁.cc.comp (continuous_id'.prodMk continuous_const)).add (prim_cont d₁.cmotion)

theorem cRate : Continuous (Function.uncurry d₁.liftRate) :=
  ((d₁.cd.sub (d₁.center_ct.comp continuous_fst)).sub d₁.jointF).div d₁.jointB
    (fun z => ((d₁.atTime z.1).positive z.2).ne')

end Path

end Label
end Material
end Recovery

end

/-! ## Physical time derivatives in the moving bending coordinate -/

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
variable {I₁ : Set ℝ}

namespace Path
variable (d₁ : Path P I₁)

theorem mass_change (i : t∈I₁) :
    HasDerivAt (fun r => (d₁.atTime r).mass) (-(d₁.atTime t).loss) t := by
  have h := d₁.rate t i P
  have v := d₁.periodic t 0
  rw [zero_add] at v
  rw [v,sub_self,zero_sub] at h
  exact h

theorem spatial (t x) :
    HasDerivAt (d₁.forward t) ((d₁.atTime t).b x/(d₁.atTime t).mass) x :=
  ((d₁.atTime t).slope x).add_const _

theorem temporal (i : t∈I₁) (x) :
    HasDerivAt (fun r => d₁.forward r x)
      ((d₁.flux t x-(d₁.atTime t).defect x+(d₁.atTime t).center)/(d₁.atTime t).mass) t := by
  have b := (d₁.atTime t).mp
  have v := (d₁.rate t i x).div (d₁.mass_change i) b.ne'
  apply (v.add (prime d₁.cmotion t)).congr_deriv
  simp only [Density.defect,Density.code,motion]
  field_simp
  ring

theorem ci_fixed (x : ℝ) : Continuous (fun r => d₁.index r x) := by
  have k (J : ℝ → ℝ → ℝ) (h : Continuous (Function.uncurry J)) :
      Continuous (fun r => J r x) :=
    h.comp (continuous_id'.prodMk (continuous_const (y:=x)))
  exact k _ d₁.ci

theorem index_rate (i : t∈I₁) (x) :
    HasDerivAt (fun r => d₁.index r x) (d₁.liftRate t (d₁.index t x)) t := by
  let a (r y : ℝ) := (d₁.atTime r).b y/(d₁.atTime r).mass
  have c : Continuous (Function.uncurry a) := d₁.jointB.div (d₁.cm.comp continuous_fst)
    (fun z => (d₁.atTime z.1).mp.ne')
  have v := d₁.ci_fixed x
  have p := (d₁.atTime t).mp
  have q := (d₁.atTime t).positive (d₁.index t x)
  apply (implicit (p:=fun r => d₁.index r x) (F:=d₁.forward) (x:=x) c d₁.spatial v (fun s => d₁.right s x)
    (d₁.temporal i (d₁.index t x)) (div_pos q p).ne').congr_deriv
  unfold liftRate a
  field_simp
  ring

theorem lap (t) : Function.Periodic (d₁.liftRate t) P := by
  intro x
  rw [liftRate,liftRate,(d₁.atTime t).defect_loop x,d₁.periodic t x,(d₁.atTime t).loop x]

end Path

end Label
end Material
end Recovery

end

/-! ## Carrying a velocity through the inverse coordinate transformation -/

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
variable {I₁ : Set ℝ}

namespace Path
variable (d₁ : Path P I₁)

def read (X : ℝ → ℝ → ℝ) (t y) := X t (d₁.index t y)
def carry (U Z : ℝ → ℝ → ℝ) (t x) := U t x+Z t x*d₁.liftRate t x

theorem read_ct {X : ℝ → ℝ → ℝ} (c : Continuous (Function.uncurry X)) :
    Continuous (Function.uncurry (d₁.read X)) :=
  c.comp (continuous_fst.prodMk d₁.ci)

theorem family {F U Z : ℝ → ℝ → ℝ}
    (i : IsOpen I₁) (c : Continuous (Function.uncurry F))
    (b : Continuous (Function.uncurry U)) (d : Continuous (Function.uncurry Z))
    (j : ∀ t x,HasDerivAt (F t) (Z t x) x)
    (l : ∀ t∈I₁,∀ x,HasDerivAt (fun s => F s x) (U t x) t) :
    Family I₁ (d₁.read F) (d₁.read (d₁.carry U Z)) := by
  refine ⟨d₁.read_ct c,d₁.read_ct (b.add (d.mul d₁.cRate)),i,?_⟩
  intro t a x
  exact chain d j (p:=fun r => d₁.index r x)
    (d₁.ci_fixed x) (l t a _) (d₁.index_rate a x)

end Path

end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Path.ci
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Path.cRate
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Path.mass_change
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Path.temporal
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Path.index_rate
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Path.family
