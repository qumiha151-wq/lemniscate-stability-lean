import LengthGrowth.LongChords.PhysicalMotion

/-! # Inverse arclength and the actual oscillator track -/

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

variable {p : Flow T K M}
variable (a₁ : SmoothStart p)

variable (j₁ : Annular p c) (h₁ : Ready K c M)
open Oscillation.Rotor

def stretch (t : ℝ) := (dataAt p t).arcSpeed ((path a₁).offset t)
theorem stretch_ct : Continuous (Function.uncurry (stretch a₁)) := by
  have r := a₁.continuous (fun γ x => speed γ x/K)
    (fun d => d.speed_joint_smooth.continuousOn.div_const K)
  let b := path a₁
  have q : Continuous (Function.uncurry (b.read (fun t => (b.atTime t).b))) := b.read_ct b.jointB
  exact (b.read_ct (X:=fun t => (dataAt p t).ρ) r).mul ((b.cm.comp continuous_fst).div q
    (fun z => ((b.atTime z.1).positive (b.index z.1 z.2)).ne'))

def restrictTime (p : Flow T K M) (s : ℝ) : Icc (0:ℝ) T :=
  ⟨max 0 (min T s),le_max_left _ _,max_le p.duration.le (min_le_left _ _)⟩

def initialAxis (i : Icc (0:ℝ) T) := axisAt a₁ first j₁ h₁ i.property

theorem label_ct : Continuous fun z : Icc (0:ℝ) T × ℝ => (initialAxis a₁ j₁ h₁ z.1).label z.2 := by
  let W := fun s => initialAxis a₁ j₁ h₁ (restrictTime p s)
  have r : Continuous (fun s => (restrictTime p s).val) :=
    continuous_const.max (continuous_const.min continuous_id)
  have z : Continuous (Function.uncurry (fun t => (W t).g)) :=
    by
      change Continuous ((Function.uncurry (stretch a₁)) ∘
        fun z : ℝ×ℝ => ((restrictTime p z.1).val,z.2))
      exact (stretch_ct a₁).comp ((r.comp continuous_fst).prodMk continuous_snd)
  have b : Continuous (Function.uncurry (fun t => (W t).label)) :=
    inverse_joint (F:=fun t => prim (W t).g) (fun t => (W t).arclength.strictMono)
      (fun x => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' z 0 x)
      (fun t => (W t).arc_right)
  have u (i : Icc (0:ℝ) T) : restrictTime p i.val=i := by
    apply Subtype.ext
    simp [restrictTime,min_eq_right i.property.2,max_eq_right i.property.1]
  have v := b.comp (show Continuous (fun z : Icc (0:ℝ) T×ℝ => (z.1.val,z.2)) from
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  apply v.congr
  intro z
  change (initialAxis a₁ j₁ h₁ (restrictTime p z.1.val)).label z.2=_
  rw [u z.1]

end Geometry
end Label
end Material
end Recovery

end

/-! ## Oscillator tracking on each time slice -/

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

variable (j₁ : Annular p c) (h₁ : Ready K c M)
open Oscillation.Rotor

theorem arc_read (f₁ : ℝ → ℝ → ℝ) (r : Continuous (Function.uncurry f₁)) :
    Continuous fun z : Icc (0:ℝ) T × ℝ =>
      (path a₁).read f₁ z.1.val ((initialAxis a₁ j₁ h₁ z.1).label z.2) :=
  ((path a₁).read_ct r).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (label_ct a₁ j₁ h₁))

theorem span_eq (i : Icc (0:ℝ) T) : total (initialAxis a₁ j₁ h₁ i).g=p.size i := by
  change total ((dataAt p i.val).arcSpeed ((path a₁).offset i))=_
  rw [Sample.length,len p i.property.1]

def tracking (o : Oscillation.Rotor.Bounds C) (m : M≤C) (v : 1/√c≤C) : Track T (scale K) c C where
  duration := p.duration
  lower := j₁.pos
  span := fun i => total (initialAxis a₁ j₁ h₁ i).g
  state := fun i => (initialAxis a₁ j₁ h₁ i).arclengthState
  length := by
    intro i
    rw [span_eq]
    exact ⟨j₁.length _ i.property,((div_le_iff₀ p.zoom).mpr (p.length _ i.property)).trans m⟩
  radius := by
    intro i x
    have b := j₁.interval i.property ((path a₁).index i ((initialAxis a₁ j₁ h₁ i).label x))
    constructor
    · exact le_trans (Real.le_sqrt_of_sq_le (by nlinarith only [j₁.pos,j₁.low] : c^2≤c))
        ((initialAxis a₁ j₁ h₁ i).root_low x)
    · apply Real.sqrt_le_iff.mpr
      exact ⟨zero_le_one.trans o.basic,b.2.trans (m.trans (by nlinarith only [o.basic]))⟩
  inv := fun i => (initialAxis a₁ j₁ h₁ i).root_inverse v
  ct := by
    simp only [span_eq]
    exact ((p.shape.length_continuousOn.div_const _).mono Icc_subset_Ici_self).domRestrict
  cu := arc_read a₁ j₁ h₁ (fun t => (dataAt p t).u)
    (a₁.continuous (fun γ x => curvature γ x/K)
      (fun d => d.curvature_joint_smooth.continuousOn.div_const K))
  cp := arc_read a₁ j₁ h₁ (fun t => (dataAt p t).p)
    (a₁.continuous (fun γ x => curvatureGradient γ x/K^2)
      (fun d => d.curvatureGradient_joint_smooth.continuousOn.div_const _))
  cf := arc_read a₁ j₁ h₁ (fun t => (dataAt p t).f)
    (a₁.continuous (fun γ x => force γ x/K)
      (fun d => d.force_joint_smooth.continuousOn.div_const K))

end Geometry
end Label
end Material
end Recovery

end

/-! ## Actual time change and the winding estimate -/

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

variable (j₁ : Annular p c) (h₁ : Ready K c M)
open Oscillation.Rotor

variable (o : Oscillation.Rotor.Bounds C) (m₀ : M≤C) (v₀ : 1/√c≤C)

theorem lost (i : Icc (0:ℝ) T) : ((tracking a₁ j₁ h₁ o m₀ v₀).state i).loss=p.loss i :=
  ((initialAxis a₁ j₁ h₁ i).loss_eq).trans
    (((lane p first i).integrals (j₁.bounds h₁ i.property) ((path a₁).offset i)).1.trans
      (cost p i.property.1))

theorem paid : (tracking a₁ j₁ h₁ o m₀ v₀).Paid (M^2) := by
  have j := p.duration.le
  have e : IntervalIntegrable p.loss volume 0 T :=
    (p.cl.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc j
  refine ⟨p.loss,e,fun i => (lost a₁ j₁ h₁ o m₀ v₀ i).symm,?_⟩
  linarith only [p.positive T,p.total (right_mem_Icc.mpr j),p.bounded (left_mem_Icc.mpr j)]

theorem at_clock (i : s∈Icc 0 1) :
    ∃ w z : Axis c (Sample.budget c (allowance M)) (scale K) (p.mass s),
    w.Aligned z ∧ (tracking a₁ j₁ h₁ o m₀ v₀).size ⟨p.phys s,p.within i⟩=w.geometric ∧
    w.cost=p.loss (p.phys s) ∧
    curve p (dualAt a₁ first) s=w.stress ∧ curve p (dualAt a₁ second) s=z.stress := by
  have b := p.within i
  have e : (dataAt p (p.phys s)).density.mass=p.mass s := regularized p b.1
  rw [←e]
  refine ⟨axisAt a₁ first j₁ h₁ b,axisAt a₁ second j₁ h₁ b,aligned _ _ _ _ _,rfl,?_,rfl,rfl⟩
  exact ((lane p first _).integrals (j₁.bounds h₁ b) ((path a₁).offset _)).1.trans (cost p b.1)

end Geometry
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.stretch_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.label_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.arc_read
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.span_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.tracking
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.lost
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.paid
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.at_clock
