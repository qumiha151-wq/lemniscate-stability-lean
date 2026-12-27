import LengthGrowth.LongChords.CommonProfile

/-! # The phase on active slices of the same profile -/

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

namespace Profile
variable {u₁ : Batch ps c C} (v₁ : Profile u₁ P τ m₁ Y₁ Y₂)
include v₁

theorem active_phase (i : s∈Icc 0 1) (h : s∈active ps) :
    functional (m₁ s) (grad Y₁ s) (grad Y₂ s)=P := by
  have e : 0<Weighted.topSpeed (weights ps) s := h
  have f : ∃ᶠ n in atTop,Weighted.topSpeed (weights ps) s/2<weights ps n s :=
    frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun n => ((ps n).speed_bounds (trim s)).1)) (half_lt_self e)
  choose j b d using fun n => ((eventually_ge_atTop n).and_frequently f).exists
  have u := v₁.subsequence (tendsto_atTop_mono b tendsto_id)
  exact u.moving (D:=(T+M^2)/(Weighted.topSpeed (weights ps) s/2)) i
    (fun _ => i) tendsto_const_nhds (fun n => (ps (j n)).loss_bound (half_pos e) (by
      have y := (d n).le
      rwa [weights,trim_eq i] at y))

theorem phase_ae :
    ∀ᵐ s ∂clockVol,0<deriv τ s → functional (m₁ s) (grad Y₁ s) (grad Y₂ s)=P := by
  filter_upwards [v₁.clock.supported,ae_restrict_mem measurableSet_Ioc] with s h i
  exact fun d => v₁.active_phase (Ioc_subset_Icc_self i) (h d)

theorem positive_mass (i : s∈Icc 0 1) : 1/(bound c M)≤m₁ s := by
  apply ge_of_tendsto' ((v₁.clock.masses u₁.high).tendsto_at i)
  intro n
  have j := (ps n).within i
  let w := axisAt (u₁.smooth n) first (u₁.annulus n) (u₁.small n) j
  rw [show (ps n).mass s=(dataAt (ps n) ((ps n).phys s)).density.mass from
    (regularized _ j.1).symm]
  rw [div_le_iff₀ (show 0<bound c M from zero_lt_one.trans_le w.large),mul_comm]
  exact (div_le_iff₀ w.mass).mp w.lower

end Profile
end Geometry
end Label
end Material
end Recovery

end

/-! ## Joint weighted recovery of actual stresses -/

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
theorem recovery :
    ∃ X Y : ℝ → Field, StronglyMeasurable X ∧ StronglyMeasurable Y ∧
      (∀ᵐ s ∂clockVol,0<deriv τ s →
        ∀ x : Icc (0:ℝ) 1,
          Frenet.floorSq (bound c M)≤N (grad Y₁ s x) (grad Y₂ s x) ∧
          X s x=recoveredX m₁ Y₁ Y₂ s x ∧ Y s x=recoveredY m₁ Y₁ Y₂ s x) ∧
      Tendsto (fun n => ∫ t,(ps n).alpha t*
        gap₂ (field (values ps (u₁.raw first) n t)) (field (values ps (u₁.raw second) n t)) (X t) (Y t)
          ∂clockVol) atTop (𝓝 0) :=
  weighted_stress u₁.high (u₁.co first) (u₁.co second) u₁.enough v₁.one v₁.two v₁.clock
    u₁.pair (u₁.raw_ct first) (u₁.raw_ct second)

end Profile
end Geometry
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Profile.active_phase
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Profile.phase_ae
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Profile.positive_mass
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Profile.recovery
