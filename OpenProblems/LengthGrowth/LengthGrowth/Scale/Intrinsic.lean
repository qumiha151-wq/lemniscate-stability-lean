import LengthGrowth.Scale.Solution

/-! Bounds and limits for the length measured from the position map. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Solution
variable {f : Family V} {S : ℝ} (h : Solution f S)
include h

theorem metric {t : ℝ} (ht : t ∈ Icc 0 S) (x : ℝ) :
    ‖deriv (f.p t).X x‖ = f.g t x := by
  have k := h.slice t ht
  rw [(k.Xq x).deriv,norm_smul,k.unit,Real.norm_eq_abs,abs_of_pos (h.chart.pos t x),mul_one]

theorem length_eq {t : ℝ} (ht : t ∈ Icc 0 S) : f.length t = f.motion.L t := by
  apply intervalIntegral.integral_congr
  exact fun _ _ => h.metric ht _

theorem energy_eq {t : ℝ} (ht : t ∈ Icc 0 S) : f.energy t = f.motion.E t := by
  let q := (f.arc t).e
  let F := fun y => ∫ s in (0:ℝ)..y, q s
  have c : Continuous q := (h.coordinates ht).ce
  have d (x : ℝ) : HasDerivAt F (q x) x :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable ..)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have j (x : ℝ) : HasDerivAt (fun y => F (walk f.g t y))
      ((f.p t).e x * f.g t x) x := by
    apply ((d _).comp x (h.chart.ds t x)).congr_deriv
    simp only [q,Arc.e,Family.arc,Family.pos,h.chart.left_inv]
  have u : Continuous (fun x => (f.p t).e x * f.g t x) :=
    (((right h.cK t).norm.pow 2).div_const _).mul (right h.chart.c t)
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => j x) (u.intervalIntegrable (μ:=volume) 0 1)
  rw [Chart.zero,show F 0 = 0 from intervalIntegral.integral_same,sub_zero] at k
  refine Eq.trans ?_ k
  apply intervalIntegral.integral_congr
  intro x _
  simp only [h.metric ht x]

variable [CompleteSpace V]

theorem length_bound (y : Tuning) (t : ℝ) (ht : t ∈ Icc 0 S) :
    f.length t ≤ 2*f.length 0 +
      y.C*((f.length 0)^y.β*f.energy 0)*S^(((2:ℝ)-y.β)/4) := by
  have z : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,h.time.le⟩
  rw [h.length_eq ht,h.length_eq z,h.energy_eq z]
  exact h.lift.length_bound y t ht

theorem energy_bound (y : Tuning) :
    f.energy S ≤ y.C*((f.length 0)^y.β*f.energy 0)^((3:ℝ)/(3-y.β))*
      S^(-y.β/(6-2*y.β)) := by
  have z : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,h.time.le⟩
  rw [h.energy_eq (show S ∈ Icc 0 S from ⟨h.time.le,le_rfl⟩),h.length_eq z,h.energy_eq z]
  exact h.lift.energy_bound y
end Solution

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [CompleteSpace V]

def Immortal (f : Family V) := ∀ S : ℝ, 0 < S → Solution f S

namespace Immortal
variable {f : Family V} (h : Immortal f)
include h

theorem global : Global f.motion := fun t ht => (h t ht).lift

theorem consequences :
    Tendsto f.energy atTop (𝓝 0) ∧ Tendsto f.length atTop atTop ∧
    Tendsto (fun t => f.length t / √t) atTop (𝓝 0) ∧
    ∀ R : ℝ, ∀ᶠ t in atTop, ∀ z : V, ∃ x ∈ Icc (0:ℝ) 1, R < ‖(f.p t).X x-z‖ := by
  have a : ∀ᶠ t in atTop, f.motion.L t = f.length t := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact ((h t ht).length_eq (t:=t) ⟨ht.le,le_rfl⟩).symm
  refine ⟨h.global.vanish.congr' ?_,h.global.spreading.congr' a,h.global.sub_half.congr' ?_,?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact ((h t ht).energy_eq (t:=t) ⟨ht.le,le_rfl⟩).symm
  · filter_upwards [a] with t ht
    exact congrArg (fun r => r/√t) ht
  · intro R
    filter_upwards [eventually_gt_atTop (0:ℝ),h.global.outside_every_ball R] with t ht k z
    obtain ⟨s,hs,v⟩ := k z
    refine ⟨undo f.g t s,⟨?_,?_⟩,v⟩
    · apply ((h t ht).chart.mono t).le_iff_le.mp
      rw [Chart.zero,(h t ht).chart.right_inv]
      exact hs.1
    · apply ((h t ht).chart.mono t).le_iff_le.mp
      rw [(h t ht).chart.right_inv]
      exact hs.2

end Immortal

end

end LengthGrowth.Scale
