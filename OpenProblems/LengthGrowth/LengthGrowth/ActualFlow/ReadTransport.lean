import LengthGrowth.ActualFlow.ReadTransportBase
import LengthGrowth.ActualFlow.ReadEnergy

/-! The affine transport contribution. A change of inputs changes both
the velocity multiplier and the spatial derivative of the response. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join.ReadFamily
set_option maxHeartbeats 750000

variable {a : Profile} {R D η K M N J ρ F T : ℝ}
  (S : ReadFamily a R D η K M N J ρ F T) {g j : Forcing} {E B : ℝ}

def advection (g : Forcing) (t x : ℝ) :=
  endRate (lengthAt R a.w t) (S.offset g t) a.w
    (driftEnd a (lengthAt R a.w t) (S.offset g t) (S.u g t)) x

def transport (g : Forcing) (t x : ℝ) :=
  S.advection g t x * deriv (S.u g t) x

theorem transport_eq (g : Forcing) :
    S.transport g = S.advection g * S.ux g := by
  funext t x
  exact congrArg (S.advection g t x * ·) (S.init.P.path_deriv S.init.modes g t x).deriv

theorem advection_cont (g : Forcing) (t : ℝ) : Continuous (S.advection g t) := by
  unfold advection endRate stretchRate
  fun_prop

private theorem ux_cont (g : Forcing) (t : ℝ) : Continuous (S.ux g t) :=
  (S.init.P.path_cont S.init.modes g 1).uncurry_left t

theorem transport_mem (g : Forcing) (t : ℝ) :
    MemLp (S.transport g t) 2 (endMeasure (lengthAt R a.w t)) := by
  rw [S.transport_eq]
  exact read_mem ((S.advection_cont g t).mul (S.ux_cont g t)) _

theorem ux_budget (hg : readBall a R D η K M N J ρ g) :
    sourceBudget R a.w η (S.ux g) (2*S.amount g) := by
  have he := S.init.P.pathJet_energy (S.domain.bounds S.init.modes) g (S.domain.small hg) 1
  refine ⟨_,he.1,?_,Eventually.of_forall (fun _ => le_rfl)⟩
  rw [amount,readAmount,← mul_assoc]
  exact he.2

theorem ux_difference (hg : readBall a R D η K M N J ρ g)
    (hj : readBall a R D η K M N J ρ j) :
    sourceBudget R a.w η (S.ux g - S.ux j) (2*readCost K M N S.init.C*‖g-j‖) := by
  have he := S.init.P.pathJet_energy_diff (S.domain.bounds S.init.modes) g j
    (S.domain.small hg) (S.domain.small hj) 1
  exact ⟨_,he.1,he.2,Eventually.of_forall (fun _ => le_rfl)⟩

theorem transport_budget (hg : readBall a R D η K M N J ρ g) (_hE : 0 ≤ E)
    (he : ∀ᵐ t ∂half, ∀ x ∈ Icc 0 (lengthAt R a.w t), |S.advection g t x| ≤ E) :
    sourceBudget R a.w η (S.transport g) (E * (2*S.amount g)) := by
  rw [S.transport_eq]
  exact (S.ux_budget hg).mul_field _ (S.advection_cont g) (S.ux_cont g) he

theorem transport_difference (hg : readBall a R D η K M N J ρ g)
    (hj : readBall a R D η K M N J ρ j) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (he : ∀ᵐ t ∂half, ∀ x ∈ Icc 0 (lengthAt R a.w t), |S.advection g t x| ≤ E)
    (hb : ∀ᵐ t ∂half, ∀ x ∈ Icc 0 (lengthAt R a.w t),
      |S.advection g t x - S.advection j t x| ≤ B) :
    sourceBudget R a.w η (S.transport g - S.transport j)
      (E * (2*readCost K M N S.init.C*‖g-j‖) + B * (2*S.amount j)) := by
  have e : S.transport g - S.transport j =
      S.advection g * (S.ux g - S.ux j) + (S.advection g - S.advection j) * S.ux j := by
    rw [S.transport_eq,S.transport_eq]
    ring
  rw [e]
  have hc (t : ℝ) : Continuous ((S.ux g - S.ux j) t) :=
    (S.ux_cont g t).sub (S.ux_cont j t)
  have hd (t : ℝ) : Continuous ((S.advection g - S.advection j) t) :=
    (S.advection_cont g t).sub (S.advection_cont j t)
  have hk := (S.domain.bounds S.init.modes).cost_pos S.domain.cost S.init.C
  have hj' := S.nonneg j
  exact ((S.ux_difference hg hj).mul_field _ (S.advection_cont g) hc he).add_precise
    ((S.ux_budget hj).mul_field _ hd (S.ux_cont j) hb) (by positivity) (by positivity)
    (Eventually.of_forall fun t => read_mem ((S.advection_cont g t).mul (hc t)) _)
    (Eventually.of_forall fun t => read_mem ((hd t).mul (S.ux_cont j t)) _)

#print axioms transport_mem
#print axioms transport_budget
#print axioms transport_difference

end LengthGrowth.RotatingFront.Rows.Join.ReadFamily
