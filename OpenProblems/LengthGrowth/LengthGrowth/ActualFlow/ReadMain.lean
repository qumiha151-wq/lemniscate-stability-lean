import LengthGrowth.ActualFlow.ReadRadius
import LengthGrowth.ActualFlow.ReadVelocity

/-! The recovered response gives a classical quarter length at every
positive time. Its velocity and its shift are stable in a single norm. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
variable {D J F T : ℝ}

namespace ReadFamily

variable (S : ReadFamily a R D η K M N J ρ F T)
variable {g j : Forcing} {t : ℝ}

theorem rate_cont (hg : readBall a R D η K M N J ρ g) :
    ContinuousOn (S.speed g) (Ici 0) := by
  have d := S.domain
  have m := S.init.modes
  have hb := S.law hg
  exact readRate_cont a (length_cont R a.w) d.ready.long (S.init.P.path_cont m g 0)
    (S.init.P.path_cont m g 1) (fun t ht =>
      S.init.P.path_slice (d.bounds m) d.weight g (d.small hg)
        (d.ready.unit (S.nonneg g) (S.enters hg)) ht) hb.cont hb.small

theorem derivative (hg : readBall a R D η K M N J ρ g) (ht : 0 < t) :
    HasDerivAt (S.offset g) (S.speed g t) t := by
  have hb := S.law hg
  exact hb.hasDerivAt (hb.velocity S.domain.ready (S.data hg)).1 ht
    ((S.rate_cont hg).continuousAt (Ici_mem_nhds ht))

theorem quarter_derivative (hg : readBall a R D η K M N J ρ g) (ht : 0 < t) :
    HasDerivAt (actualQuarter a R (S.offset g))
      (-driftEnd a (lengthAt R a.w t) (S.offset g t) (S.u g t)) t := by
  apply ((length_deriv R a.w ht).add (S.derivative hg ht)).congr_deriv
  unfold speed selectedRate lengthVelocity lengthRate offset
  ring

theorem original_iff (hg : readBall a R D η K M N J ρ g) (ha : Matching.Front a)
    (ht : 0 < t) (hu : ContDiff ℝ 4 (S.u g t))
    (hj : ∀ x ∈ Icc 0 (lengthAt R a.w t), DifferentiableAt ℝ (Function.uncurry (S.u g)) (t,x)) :
    originalAt (actualQuarter a R (S.offset g))
      (reconstruct a (lengthAt R a.w) (S.offset g) (S.u g)) t ↔ reducedAt a R (S.u g) t :=
  ((S.path hg).reduced_iff S.domain.ready ha S.domain.weight (S.nonneg g) (S.enters hg)
    ht ((S.rate_cont hg).continuousAt (Ici_mem_nhds ht)) hu hj).symm

def sensitivity (D ω η K M N J : ℝ) := 2*D * endCost ω η * readCost K M N (3+J)

theorem lip (hg : readBall a R D η K M N J ρ g) (hj : readBall a R D η K M N J ρ j) :
    (∫ t, |S.speed g t - S.speed j t| ∂half) ≤
      sensitivity D a.w η K M N J * (Real.sqrt R * ‖g-j‖) ∧
    ∀ t, |S.offset g t - S.offset j t| ≤
      sensitivity D a.w η K M N J * (Real.sqrt R * ‖g-j‖) := by
  have d := S.domain
  have hu := d.bounds S.init.modes
  have he := mul_nonneg (hu.cost_pos d.cost (3+J)).le (norm_nonneg (g-j))
  have hv := (S.path hg).lipschitz (S.path hj) d.ready d.weight (S.nonneg _)
    (S.nonneg _) (S.enters hg) (S.enters hj) he (half_pos.mono fun t ht =>
      (S.init.P.path_lip hu g j (d.small hg) (d.small hj) ht.le).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (d.cost_le S.init.center)
          (norm_nonneg _)) (Real.exp_pos _).le))
  rw [show sensitivity D a.w η K M N J * (Real.sqrt R * ‖g-j‖) =
    2*D * (endCost a.w η * Real.sqrt R * (readCost K M N (3+J) * ‖g-j‖)) by
      unfold sensitivity; ring]
  exact hv

end ReadFamily

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.quarter_derivative
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.original_iff
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.lip
