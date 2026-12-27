import LengthGrowth.LongChords.PhysicalWinding

/-! # Actual coordinates on a sequence of annular flows -/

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

open Oscillation.Rotor Planar
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

def bound (c M : ℝ) := Sample.budget c (allowance M)

structure Batch (ps : ∀ n,Flow T (k₁ n) M) (c C : ℝ) : Prop where
  smooth : ∀ n,SmoothStart (ps n)
  annulus : ∀ n,Annular (ps n) c
  small : ∀ n,Ready (k₁ n) c M
  high : Tendsto k₁ atTop atTop
  rotor : Oscillation.Rotor.Bounds C
  upper : M≤C
  inverse : 1/√c≤C
  enough : Frenet.price c (bound c M)≤C

theorem prepare (a : ∀ n,SmoothStart (ps n)) (b : ∀ n,Annular (ps n) c)
    (h : Tendsto k₁ atTop atTop) :
    ∃ C,∃ j : ℕ → ℕ, StrictMono j ∧
      Batch (k₁:=k₁ ∘ j) (fun n => ps (j n)) c C := by
  obtain ⟨r,q⟩ := Oscillation.Rotor.bounded
  obtain ⟨N,v⟩ := eventually_atTop.1 (ready h (b 0).pos M)
  let C := max r (max M (max (1/√c) (Frenet.price c (bound c M))))
  let j : ℕ → ℕ := fun n => n+N
  have l : StrictMono j := fun _ _ i => Nat.add_lt_add_right i N
  refine ⟨C,j,l,fun n => a _,fun n => b _,fun n => v _ (Nat.le_add_left N n),
    h.comp l.tendsto_atTop,q C (le_max_left _ _),?_,?_,?_⟩
  all_goals unfold C;grind

namespace Batch
variable (u₁ : Batch ps c C)

def tracks (n) := tracking (u₁.smooth n) (u₁.annulus n) (u₁.small n)
  u₁.rotor u₁.upper u₁.inverse

include u₁

theorem little : Tendsto (fun n => scale (k₁ n)) atTop (𝓝 0) := by
  simpa only [scale,one_div,Pi.inv_def,Function.comp_def] using
    ((tendsto_pow_atTop (by decide : 2≠0)).comp u₁.high).inv_tendsto_atTop

theorem sub {j : ℕ → ℕ} (l : Tendsto j atTop atTop) :
    Batch (k₁:=k₁ ∘ j) (fun n => ps (j n)) c C :=
  ⟨fun _ => u₁.smooth _,fun _ => u₁.annulus _,fun _ => u₁.small _,
    u₁.high.comp l,u₁.rotor,u₁.upper,u₁.inverse,u₁.enough⟩

end Batch
end Geometry
end Label
end Material
end Recovery

end

/-! ## Coordinates on the loss clock -/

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

open Oscillation.Rotor Planar
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

namespace Batch
variable (u₁ : Batch ps c C)

def pos (l : Projection) (n) := positionExt (u₁.smooth n) l
def rate (l : Projection) (n) := velocity (u₁.smooth n) l
def dual (l : Projection) (n) := dualAt (u₁.smooth n) l
def raw (l : Projection) (n) := rawAt (u₁.smooth n) l

theorem co (l) (n) :
    Coordinate (ps n) c (bound c M) (u₁.pos l n) (u₁.rate l n) (u₁.dual l n) :=
  coordinate (u₁.smooth n) l (u₁.annulus n) (u₁.small n)

theorem pair (n) :
    Matched (ps n) c (bound c M) (u₁.dual first n) (u₁.dual second n)
      (u₁.raw first n) (u₁.raw second n) :=
  matched (u₁.smooth n) (u₁.annulus n) (u₁.small n)

theorem raw_ct (l) (n) :
    ContinuousOn (Function.uncurry (values ps (u₁.raw l) n)) (Icc 0 1 ×ˢ Icc 0 1) := by
  let p := ps n
  have a : Continuous (Function.uncurry (rawAt (u₁.smooth n) l)) := by
    apply (path (u₁.smooth n)).read_ct
      (X:=fun t x => l.L (stress (curveAt p t).position x)/(k₁ n)^2)
    apply (u₁.smooth n).continuous (fun γ x => l.L (stress γ x)/(k₁ n)^2)
    intro I d
    exact (l.L.continuous.comp_continuousOn d.stress_joint_smooth.continuousOn).div_const _
  change ContinuousOn ((Function.uncurry (rawAt (u₁.smooth n) l)) ∘
    (fun z : ℝ×ℝ => (p.phys z.1,z.2))) (Icc 0 1 ×ˢ Icc 0 1)
  apply a.comp_continuousOn
  exact (((p.lipschitz.1.continuousOn).comp continuousOn_fst
    (fun _ i => i.1)).prodMk continuousOn_snd)

end Batch
end Geometry
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.prepare
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Batch.little
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Batch.sub
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Batch.co
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Batch.pair
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Batch.raw_ct
