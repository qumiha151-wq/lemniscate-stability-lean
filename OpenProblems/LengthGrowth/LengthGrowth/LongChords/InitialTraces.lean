import LengthGrowth.LongChords.MaterialBalance

/-! # Initial traces and the time-dependent bending label -/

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

namespace Geometry
variable (r₀ : PeriodicRegularPosition) (k₀ : 0<K)

/-- Smoothness at the initial face, in the sense of local smooth extension.
The equation itself is only used for strictly positive times. -/
def SmoothStart (p : Flow T K M) : Prop :=
  ∃ I : Set ℝ,0∈I ∧ ∃ c : SmoothPeriodicImmersion I,
    ∀ t∈I,0≤t → c.position t=p.shape.position t

variable {p : Flow T K M}

theorem SmoothStart.continuous {E : Type} [TopologicalSpace E]
    (a : SmoothStart p) (J : (ℝ → ℂ) → ℝ → E)
    (h : ∀ {I : Set ℝ} (d : SmoothPeriodicImmersion I),
      ContinuousOn (fun z : ℝ×ℝ => J (d.position z.1) z.2) (I ×ˢ univ)) :
    Continuous (fun z : ℝ×ℝ => J (p.shape.position (max 0 z.1)) z.2) := by
  let φ : ℝ×ℝ → ℝ×ℝ := fun z => (max 0 z.1,z.2)
  have b : Continuous φ := (continuous_const.max continuous_fst).prodMk continuous_snd
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have ext : ∃ I : Set ℝ,(φ z).1∈I ∧ ∃ d : SmoothPeriodicImmersion I,
      ∀ t∈I,0≤t → d.position t=p.shape.position t := by
    rcases lt_or_ge 0 z.1 with v|v
    · exact ⟨Ioi 0,lt_max_of_lt_right v,p.shape.interior,fun _ _ _ => rfl⟩
    · simpa only [φ,max_eq_left v,SmoothStart] using a
  obtain ⟨I,i,d,e⟩ := ext
  have l := ((h d).continuousAt ((d.time_open.prod isOpen_univ).mem_nhds
    (show φ z∈I ×ˢ (univ : Set ℝ) from ⟨i,mem_univ _⟩))).comp b.continuousAt
  apply l.congr
  filter_upwards [(continuous_fst.comp b).continuousAt (x:=z) (d.time_open.mem_nhds i)] with w hw
  change J (d.position (max 0 w.1)) w.2=_
  rw [e (max 0 w.1) hw (le_max_left _ _)]

end Geometry
end Label
end Material
end Recovery

end

/-! ## The actual time-dependent label -/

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

namespace Geometry
variable (r₀ : PeriodicRegularPosition) (k₀ : 0<K)

variable {p : Flow T K M}
variable (a₁ : SmoothStart p)

def path : Path p.shape.period (Ioi 0) where
  atTime := fun t => (dataAt p t).density
  flux := fun t => (dataAt p t).F
  jointB := a₁.continuous (fun γ => densityB γ K) fun d =>
    (d.speed_joint_smooth.continuousOn.div_const K).mul
      ((((d.curvature_joint_smooth.continuousOn.div_const K).pow 2).div_const _).add continuousOn_const)
  jointH := by
    apply a₁.continuous (fun γ => densityH γ K)
    intro I d
    have f := d.force_joint_smooth.continuousOn.div_const K
    have u := d.curvature_joint_smooth.continuousOn.div_const K
    exact (d.speed_joint_smooth.continuousOn.div_const K).mul
      ((f.pow 2).sub ((continuousOn_const.mul u).mul f))
  jointF := by
    simp only [dataAt,current_eq]
    apply a₁.continuous (fun γ => current γ K)
    intro I d
    have r := d.arcDerivative_joint_smooth (f:=fun t => force (d.position t)) d.force_joint_smooth
    exact (((d.curvatureGradient_joint_smooth.continuousOn.mul d.force_joint_smooth.continuousOn).sub
      (d.curvature_joint_smooth.continuousOn.mul r.continuousOn)).div_const _)
  periodic := fun t => (dataAt p t).pF
  rate := fun _ i => balance p i

end Geometry
end Label
end Material
end Recovery

end

/-! ## Time primitives across zero -/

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

namespace Geometry
variable (r₀ : PeriodicRegularPosition) (k₀ : 0<K)

variable {F U : ℝ → ℝ → ℝ}

def extend (F U : ℝ → ℝ → ℝ) (t y : ℝ) :=
  F 0 y+∫ s in 0..t,U s y

theorem continued (a : Family (Ioi 0) F U) : Family univ (extend F U) U ∧
    ∀ t,0≤t → extend F U t=F t := by
  have u (y : ℝ) : Continuous (fun t => U t y) :=
    a.jointU.comp (continuous_id.prodMk continuous_const)
  have j : Continuous (Function.uncurry fun y s => U s y) :=
    a.jointU.comp (continuous_snd.prodMk continuous_fst)
  have l := intervalIntegral.continuous_parametric_primitive_of_continuous (a₀:=0) (μ:=volume) j
  refine ⟨⟨(a.joint.comp (continuous_const.prodMk continuous_snd)).add
    (l.comp (continuous_snd.prodMk continuous_fst)),a.jointU,isOpen_univ,?_⟩,?_⟩
  · intro t _ y
    exact (intervalIntegral.integral_hasDerivAt_right ((u y).intervalIntegrable _ _)
      ((u y).stronglyMeasurableAtFilter _ _) (u y).continuousAt).const_add _
  · intro t ht
    funext y
    have c : Continuous (fun s => F s y) := a.joint.comp (continuous_id.prodMk continuous_const)
    have v := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht c.continuousOn
      (fun s i => a.material s i.1 y) ((u y).intervalIntegrable _ _)
    unfold extend
    rw [v]
    ring

end Geometry
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.SmoothStart.continuous
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.path
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.continued
