import SolitonClassification.Mirror.MarkedThreshold

/-! # A uniform forbidden return window for either noncircular axis -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

def band := Icc (1/2:ℝ) (3/2)

variable {a : ℝ} (i : Axis a)
include i

theorem Axis.different {t : ℝ} (b : t∈band) : stripe a t≠1 := by
  have d := quarterMass_pos a
  have v : 0<anomaly a (quarterMass a*t) := by
    rw [←anomaly_zero i.1]
    exact anomaly_mono i.1 (mul_pos d (by linarith [b.1]))
  have l : anomaly a (quarterMass a*t)<π := by
    have y := anomaly_mono i.1
      (show quarterMass a*t<0+2*quarterMass a by nlinarith [b.2])
    rwa [Oval.anomaly_step i.1,anomaly_zero i.1,zero_add] at y
  have q : 1-a^2≠0 := by
    intro e
    exact i.2.1 ((sq_eq_sq₀ i.1.le zero_le_one).mp (by linarith))
  rw [stripe,width,weight_form,Ne,sub_eq_self]
  exact mul_ne_zero q (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi v l)).ne'

theorem Axis.isolation : ∃ ε : ℝ, 0<ε ∧ ∀ x∈band, ε≤|1-stripe a x| := by
  have w : Continuous (width a) :=
    continuous_iff_continuousAt.mpr fun s => (width_d i.1 s).continuousAt
  have v : Continuous (stripe a) := w.comp (continuous_const.mul continuous_id')
  obtain ⟨t,b,r⟩ := isCompact_Icc.exists_isMinOn (show band.Nonempty from ⟨1,by norm_num [band]⟩)
    (continuous_const (y:=(1:ℝ)) |>.sub v |>.abs |>.continuousOn)
  exact ⟨_,abs_pos.mpr (sub_ne_zero.mpr (i.different b).symm),fun _ f => r f⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Axis.isolation
