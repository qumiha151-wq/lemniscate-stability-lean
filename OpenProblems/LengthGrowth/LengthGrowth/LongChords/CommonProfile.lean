import LengthGrowth.LongChords.ActualSequence

/-! # Common selection of winding periods, clocks and positions -/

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

structure Profile (u₁ : Batch ps c C) (P : ℝ) (τ m₁ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) : Prop where
  positive : 0<P
  clock : Clocks ps τ m₁
  one : Converge ps (u₁.pos first) C Y₁
  two : Converge ps (u₁.pos second) C Y₂
  winding : Tendsto (fun n => mean*(u₁.tracks n).quantum) atTop (𝓝 P)

theorem Batch.extract (u₁ : Batch ps c C) :
    ∃ j : ℕ → ℕ,∃ a : StrictMono j,∃ P τ m₁ Y₁ Y₂,
      Profile (u₁.sub a.tendsto_atTop) P τ m₁ Y₁ Y₂ := by
  obtain ⟨P,p,i,b,r⟩ := period_limit u₁.tracks u₁.rotor
    (b:=M^2) (fun n => paid (u₁.smooth n) (u₁.annulus n) (u₁.small n)
      u₁.rotor u₁.upper u₁.inverse) u₁.little
  let u₂ := u₁.sub b.tendsto_atTop
  obtain ⟨j,d,τ,m₁,Y₁,Y₂,h,f,g⟩ := position_subsequence
    u₂.high (u₂.co first) u₂.enough (u₂.co second)
  exact ⟨i ∘ j,b.comp d,P,τ,m₁,Y₁,Y₂,p,h,f,g,r.comp d.tendsto_atTop⟩

theorem select (a : ∀ n,SmoothStart (ps n)) (b : ∀ n,Annular (ps n) c)
    (h : Tendsto k₁ atTop atTop) :
    ∃ j : ℕ → ℕ,StrictMono j ∧ ∃ C,
      ∃ u₁ : Batch (k₁:=k₁ ∘ j) (fun n => ps (j n)) c C,∃ P τ m₁ Y₁ Y₂,
        Profile u₁ P τ m₁ Y₁ Y₂ := by
  obtain ⟨C,i,q,u₁⟩ := prepare a b h
  obtain ⟨j,r,s⟩ := u₁.extract
  exact ⟨i ∘ j,q.comp r,C,u₁.sub r.tendsto_atTop,s⟩

end Geometry
end Label
end Material
end Recovery

end

/-! ## The geometric phase at moving times -/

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

namespace Profile
variable {u₁ : Batch ps c C} (v₁ : Profile u₁ P τ m₁ Y₁ Y₂)
include v₁

theorem subsequence {j : ℕ → ℕ} (h : Tendsto j atTop atTop) :
    Profile (u₁.sub h) P τ m₁ Y₁ Y₂ :=
  ⟨v₁.positive,v₁.clock.subsequence h,v₁.one.subsequence h,v₁.two.subsequence h,v₁.winding.comp h⟩

theorem moving {r₁ : ℕ → ℝ} (i : s∈Icc 0 1) (k : ∀ n,r₁ n∈Icc 0 1)
    (l : Tendsto r₁ atTop (𝓝 s)) (d : ∀ n,(ps n).loss ((ps n).phys (r₁ n))≤D) :
    functional (m₁ s) (grad Y₁ s) (grad Y₂ s)=P := by
  let a : ℕ → Icc (0:ℝ) T := fun n => ⟨(ps n).phys (r₁ n),(ps n).within (k n)⟩
  have e := endpoint_phase (G:=fun n => (u₁.tracks n).size (a n))
    u₁.high (u₁.co first) (u₁.co second) u₁.enough k d v₁.one v₁.two i l v₁.clock
    (fun n => at_clock (u₁.smooth n) (u₁.annulus n) (u₁.small n)
      u₁.rotor u₁.upper u₁.inverse (k n))
  have f : ∀ n,((u₁.tracks n).state (a n)).loss≤D :=
    fun n => (lost (u₁.smooth n) (u₁.annulus n) (u₁.small n)
      u₁.rotor u₁.upper u₁.inverse (a n)).trans_le (d n)
  exact tendsto_nhds_unique e
    (bounded_loss_limit u₁.tracks u₁.rotor u₁.little a f v₁.winding)

end Profile
end Geometry
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Batch.extract
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.select
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Profile.subsequence
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Profile.moving
