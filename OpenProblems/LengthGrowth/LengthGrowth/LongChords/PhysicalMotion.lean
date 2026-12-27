import LengthGrowth.LongChords.InitialTraces

/-! # Physical coordinates and matching stress components -/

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

structure Projection where
  L : ℂ →L[ℝ] ℝ
  bd : ∀ x,|L x|≤‖x‖

def first : Projection := ⟨Complex.reCLM,Complex.abs_re_le_norm⟩
def second : Projection := ⟨Complex.imCLM,Complex.abs_im_le_norm⟩

variable (p : Flow T K M) (l₀ : Projection)
def lane (t : ℝ) : (dataAt p t).Component :=
  component (curveAt p t) p.zoom (p.shape.position 0 0) l₀.L l₀.bd

def point (t : ℝ) := (lane p l₀ t).X
def space (t x : ℝ) := (dataAt p t).ρ x*(lane p l₀ t).T x
def normalRate (t x : ℝ) := -(dataAt p t).f x*(lane p l₀ t).N x

theorem material (i : 0<t) (x) :
    HasDerivAt (fun s => point p l₀ s x) (normalRate p l₀ t x) t := by
  have k := l₀.L.hasFDerivAt.comp_hasDerivAt t (p.flow t i x)
  refine HasDerivAt.congr_of_eventuallyEq ?_
    (f:=fun s => (l₀.L (p.shape.position s x)-l₀.L (p.shape.position 0 0))/K) ?_
  · apply ((k.sub_const _).div_const _).congr_deriv
    simp only [normalRate,lane,component,curveAt,dataAt,sample,regularPositionAt,
      max_eq_right i.le,neg_mul,map_neg,←Complex.real_smul,map_smul,smul_eq_mul]
    ring
  · filter_upwards [Ioi_mem_nhds i] with r j
    simp only [point,lane,curveAt,component,regularPositionAt,max_eq_right (show 0<r from j).le]

end Geometry
end Label
end Material
end Recovery

end

/-! ## Motion in the new coordinate -/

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
variable (l₀ : Projection)

def position := (path a₁).read (point p l₀)
def velocity := (path a₁).read ((path a₁).carry (normalRate p l₀) (space p l₀))
def positionExt := extend (position a₁ l₀) (velocity a₁ l₀)

theorem evolution : Family (Ioi 0) (position a₁ l₀) (velocity a₁ l₀) := by
  apply (path a₁).family isOpen_Ioi
  · apply a₁.continuous (fun γ x => (l₀.L (γ x)-l₀.L (p.shape.position 0 0))/K)
    intro I d
    exact ((l₀.L.continuous.comp_continuousOn d.joint_smooth.continuousOn).sub
      continuousOn_const).div_const _
  · apply a₁.continuous (fun γ x => -(force γ x/K)*l₀.L (normal γ x))
    intro I d
    exact (d.force_joint_smooth.continuousOn.div_const K).neg.mul
      (l₀.L.continuous.comp_continuousOn d.normal_joint_smooth.continuousOn)
  · apply a₁.continuous (fun γ x => speed γ x/K*l₀.L (tangent γ x))
    intro I d
    exact (d.speed_joint_smooth.continuousOn.div_const K).mul
      (l₀.L.continuous.comp_continuousOn d.tangent_joint_smooth.continuousOn)
  · exact fun t => (lane p l₀ t).dx
  · exact fun _ i => material p l₀ i

theorem origin : position a₁ l₀ 0 0=0 := by
  have j := (path a₁).left 0 0
  rw [show (path a₁).forward 0 0=0 by
    simp [Path.forward,Path.offset,Density.code,prim]] at j
  change point p l₀ 0 ((path a₁).index 0 0)=_
  rw [j]
  simp [point,lane,component,curveAt,regularPositionAt]

end Geometry
end Label
end Material
end Recovery

end

/-! ## Physical positions in the abstract estimates -/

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
variable (l₀ : Projection)

def rawAt (t : ℝ) := (dataAt p t).density.pull ((path a₁).offset t)
  (fun x => l₀.L (stress (curveAt p t).position x)/K^2)

def dualAt (t : ℝ) := (dataAt p t).density.pull ((path a₁).offset t)
  (fun x => (dataAt p t).density.mass*
    ((bend (dataAt p t).u x*(lane p l₀ t).T x+(dataAt p t).p x*(lane p l₀ t).N x)/
      stress2 (dataAt p t).u (dataAt p t).p x))

def axisAt (j : Annular p c) (h : Ready K c M) (i : t∈Icc 0 T) :=
  (lane p l₀ t).axis (j.bounds h i) ((path a₁).offset t)

theorem coordinate (j : Annular p c) (h : Ready K c M) :
    Coordinate p c (Sample.budget c (allowance M))
      (positionExt a₁ l₀) (velocity a₁ l₀) (dualAt a₁ l₀) := by
  obtain ⟨f,e⟩ := continued (evolution a₁ l₀)
  refine ⟨⟨univ,subset_univ _,f⟩,?_,h.1,?_⟩
  · rw [positionExt,e 0 le_rfl,origin]
  intro t i
  let b := j.bounds h i
  let u := (lane p l₀ t).integrals b ((path a₁).offset t)
  refine ⟨_,axisAt a₁ l₀ j h i,((cost p i.1).symm.trans u.1.symm),e t i.1,?_,rfl,u.2⟩
  exact funext fun y => ((lane p l₀ t).velocity b ((path a₁).offset t) y).symm

end Geometry
end Label
end Material
end Recovery

end

/-! ## Matching the two components on the loss clock -/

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

theorem matched (j : Annular p c) (h : Ready K c M) :
    Matched p c (Sample.budget c (allowance M))
      (dualAt a₁ first) (dualAt a₁ second) (rawAt a₁ first) (rawAt a₁ second) := by
  intro s l
  have i := p.within l
  have e : (dataAt p (p.phys s)).density.mass=p.mass s := regularized p i.1
  rw [←e]
  refine ⟨axisAt a₁ first j h i,axisAt a₁ second j h i,
    aligned _ _ _ _ _,rfl,rfl,?_,?_⟩
  · exact funext fun y => (projected _ _ _ first.L first.bd _ _ y).symm
  · exact funext fun y => (projected _ _ _ second.L second.bd _ _ y).symm

end Geometry
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.material
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.evolution
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.origin
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.coordinate
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.matched
