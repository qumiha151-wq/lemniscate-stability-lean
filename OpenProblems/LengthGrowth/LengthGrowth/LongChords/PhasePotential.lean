import LengthGrowth.LongChords.PhaseTranslation

/-! # The phase primitive with a prescribed mean and its weak time derivative -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

def positionOf (f : ℝ → ℝ) (a x) := prim f x+(a-total (prim f))

theorem normal_test (i : Continuous φ) (l : Periodic φ) :
    ContDiff ℝ 1 (potentialOf φ) ∧ Periodic (potentialOf φ) ∧
      deriv (potentialOf φ)=(fun x => total φ-φ x) ∧ potentialOf φ 0=0 ∧ potentialOf φ 1=0 := by
  have r (x) : HasDerivAt (potentialOf φ) (total φ-φ x) x := by
    simpa only [one_mul] using! ((hasDerivAt_id' x).mul_const (total φ)).sub (prime i x)
  refine ⟨(contDiff_id.mul contDiff_const).sub (primitive_ct i),?_,funext fun x => (r x).deriv,
    by simp [potentialOf,prim],by simp [potentialOf,prim,total]⟩
  intro x
  have k : LocInt φ := fun _ _ => i.intervalIntegrable _ _
  rw [potentialOf,potentialOf,k.jump l]
  ring

theorem position_mean (h : LocInt f) (a) : total (positionOf f a)=a := by
  have e := (h.prim_ct.intervalIntegrable (0:ℝ) 1 (μ:=volume))
  unfold positionOf total
  rw [intervalIntegral.integral_add e intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,one_smul]
  ring

theorem position_ct (h : LocInt f) (a) : Continuous (positionOf f a) :=
  h.prim_ct.add continuous_const

theorem position_jump (h : LocInt f) (p : Periodic f) (a x) :
    positionOf f a (x+1)=positionOf f a x+total f := by
  unfold positionOf
  rw [h.jump p]
  ring

theorem position_ac (h : LocInt f) (a) :
    AbsolutelyContinuousOnInterval (positionOf f a) 0 1 :=
  ((h 0 1).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).add
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval

theorem position_deriv (h : LocInt f) (a) :
    deriv (positionOf f a)=ᵐ[clockVol] f := by
  filter_upwards [on_clock,ae_restrict_of_ae (h 0 1).ae_hasDerivAt_integral] with x i d
  exact ((d (Icc_subset_uIcc i) 0 left_mem_uIcc).add_const (a-total (prim f))).deriv

theorem position_pair (h : LocInt f) (i : Continuous φ) (l : Periodic φ) (a) :
    pair φ (positionOf f a)=total φ*a+pair (potentialOf φ) f := by
  obtain ⟨k,_,r,u,v⟩ := normal_test i l
  have e := k.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul
    (position_ac h a)
  have w : pair (potentialOf φ) f=pair (potentialOf φ) (deriv (positionOf f a)) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le zero_le_one]
    exact (position_deriv h a).mono fun _ g => congrArg (_*·) g.symm
  rw [w,pair,pair,e,u,v,r,zero_mul,zero_mul,sub_self,zero_sub]
  simp only [sub_mul]
  have z := position_ct h a
  rw [intervalIntegral.integral_sub (z.intervalIntegrable _ _ |>.const_mul _)
    ((z.intervalIntegrable _ _).continuousOn_mul i.continuousOn),intervalIntegral.integral_const_mul,
      show (∫ x in (0:ℝ)..1,positionOf f a x)=a from position_mean h a]
  ring

end Balance
end Material
end Recovery

end

/-! ## Translation and centered rates -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

theorem density_loop (m₁ Y₁ Y₂ t) : Periodic (densityAt m₁ Y₁ Y₂ t) := by
  intro x
  rw [densityAt,densityAt,deriv_loop (period Y₁ t),deriv_loop (period Y₂ t)]

theorem density_loc (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) (t) :
    LocInt (densityAt m₁ Y₁ Y₂ t) :=
  full_int (density_loop _ _ _ _) (density_sq v₁ d t).1

theorem current_int (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    ∀ᵐ t ∂clockVol,IntervalIntegrable (current m₁ τ Y₁ Y₂ t) volume 0 1 := by
  have r := route v₁ d
  filter_upwards [regular_slices v₁ d,r.one.rows,r.two.rows,current_stop v₁] with t e a b l
  by_cases p : 0<deriv τ t
  · exact phaseFlux_int (e p).local_loss.data a.rate.1 b.rate.1
  rw [l p]
  exact intervalIntegrable_const

theorem pair_center (h : IntervalIntegrable f volume 0 1) (i : Continuous φ) (u) :
    pair (fun x => u-φ x) f=u*pair (fun _ => 1) f-pair φ f := by
  simp only [pair,sub_mul,one_mul]
  rw [intervalIntegral.integral_sub (h.const_mul _) (h.continuousOn_mul i.continuousOn),
    intervalIntegral.integral_const_mul]

theorem rate_center (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (i : Continuous φ) (l : Periodic φ) :
    ∀ᵐ t ∂clockVol,weightedRate (deriv (potentialOf φ)) m₁ τ ν Y₁ Y₂ t=
      total φ*weightedRate (fun _ => 1) m₁ τ ν Y₁ Y₂ t-weightedRate φ m₁ τ ν Y₁ Y₂ t := by
  filter_upwards [current_int v₁ d] with t p
  have q := (route v₁ d).slice t
  have g := bounded_int (fine_meas i _ _ _) (fine_bound q i l 0)
  have j := bounded_int (fine_meas (χ:=fun _ => (1:ℝ)) continuous_const _ _ _)
    (fine_bound q continuous_const (fun _ => rfl) 0)
  have b : fine 0 (fun x => total φ-φ x) (lift Y₁ t) (lift Y₂ t)=
      fun x => total φ*fine 0 (fun _ => 1) (lift Y₁ t) (lift Y₂ t) x-
        fine 0 φ (lift Y₁ t) (lift Y₂ t) x := by
    funext x
    simp [fine,sub_mul]
  rw [(normal_test i l).2.2.1,weightedRate,b,flux_sub (d.positive t) (j.const_mul _) g,
    flux_mul (d.positive t) j,pair_center p i,weightedRate,weightedRate]
  ring

def potential (m₁ τ : ℝ → ℝ) (ν : ℝ → Field → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (t) :=
  positionOf (densityAt m₁ Y₁ Y₂ t) (prim (weightedRate (fun _ => 1) m₁ τ ν Y₁ Y₂) t)

theorem potential_jump (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (i : t∈inside T τ) (x) :
    potential m₁ τ ν Y₁ Y₂ t (x+1)=potential m₁ τ ν Y₁ Y₂ t x+P := by
  rw [potential,position_jump (density_loc v₁ d t) (density_loop _ _ _ _),density_total v₁ d i]

end Balance
end Material
end Recovery

end

/-! ## Transport of the phase primitive against continuous tests -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

theorem segment_int (h : IntervalIntegrable f volume 0 1) (l : 0≤a) (i : b≤1) (u : a≤b) :
    IntervalIntegrable f volume a b :=
  h.mono_set (by rw [uIcc_of_le u,uIcc_of_le zero_le_one];exact Icc_subset_Icc l i)

theorem potential_motion (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (p : Continuous φ) (l : Periodic φ) (i : a∈inside T τ) (o : b∈inside T τ) (k : a≤b) :
    IntervalIntegrable (weightedRate φ m₁ τ ν Y₁ Y₂) volume a b ∧
    pair φ (potential m₁ τ ν Y₁ Y₂ b)-pair φ (potential m₁ τ ν Y₁ Y₂ a)=
      ∫ t in a..b,weightedRate φ m₁ τ ν Y₁ Y₂ t := by
  obtain ⟨j,w,_⟩ := normal_test p l
  obtain ⟨u,h⟩ := conservation v₁ d j w i o k
  have f := mean_int v₁ d
  have s := segment_int f i.1.1 o.1.2 k
  have e : weightedRate φ m₁ τ ν Y₁ Y₂ =ᵐ[volume.restrict (uIoc a b)] fun t =>
      total φ*weightedRate (fun _ => 1) m₁ τ ν Y₁ Y₂ t-
        weightedRate (deriv (potentialOf φ)) m₁ τ ν Y₁ Y₂ t := by
    rw [uIoc_of_le k,←clock_on i.1.1 o.1.2]
    filter_upwards [ae_restrict_of_ae (rate_center v₁ d p l)] with t r
    rw [r,sub_sub_cancel]
  have v := s.const_mul (total φ)
  constructor
  · exact (v.sub u).congr_ae e.symm
  rw [intervalIntegral.integral_congr_ae_restrict e,intervalIntegral.integral_sub v u,
    intervalIntegral.integral_const_mul,potential,potential,position_pair (density_loc v₁ d b) p l,
    position_pair (density_loc v₁ d a) p l,prim,prim,←intervalIntegral.integral_add_adjacent_intervals
      (segment_int f le_rfl i.1.2 i.1.1) s]
  linarith only [h]

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.normal_test
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.position_mean
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.position_jump
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.position_ac
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.position_deriv
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.position_pair
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.density_loop
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.density_loc
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.current_int
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.rate_center
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.potential_jump
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.potential_motion
