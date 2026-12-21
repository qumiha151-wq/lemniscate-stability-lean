import LengthGrowth.TwoEnds.GridMoments

/-! # Rescaling an absolutely continuous chain by its primitive identities -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Arc
variable {f g p q : ℝ → ℝ}

theorem Link.part (h : Link l f g) (hs : s ∈ Icc 0 l) : Link s f g := by
  have v := hs.1.trans hs.2
  have k : endMeasure s ≤ endMeasure l :=
    Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl
  refine ⟨h.ac.mono ?_,ae_mono k h.rate⟩
  rw [uIcc_of_le hs.1,uIcc_of_le v]
  exact Icc_subset_Icc_right hs.2

def scale (l : ℝ) (f : ℝ → ℝ) (s : ℝ) := f (l*s)

theorem Link.scale_link {J K : ℝ → ℝ} (hl : 1 ≤ l) (j : ∀ u, K u = l*J (l*u))
    (h : Link l f (fun s => J s*g s)) :
    Link 1 (scale l f) (fun u => K u * scale l g u) := by
  have r := zero_lt_one.trans_le hl
  have e (u : ℝ) : K u * scale l g u = l*(J (l*u)*g (l*u)) := by
    rw [j,scale,mul_assoc]
  simp_rw [e]
  have k := (intervalIntegrable_iff_integrableOn_Ioc_of_le r.le).mpr (h.integrable r.le)
  have m : IntervalIntegrable (fun u => J (l*u)*g (l*u)) volume 0 1 := by
    simpa only [zero_div,div_self r.ne'] using k.comp_mul_left (c := l)
  apply from_primitive zero_le_one (m.const_mul l)
  intro u hu
  have v : l*u ∈ Icc 0 l := ⟨mul_nonneg r.le hu.1,mul_le_of_le_one_right r.le hu.2⟩
  rw [scale,scale,mul_zero,intervalIntegral.integral_const_mul,
    ← scaled_integral l u (fun s => J s*g s),intervalIntegral.integral_of_le v.1]
  exact ((h.part v).integral v.1).symm

theorem Tower.scaled {J K r : ℝ → ℝ} (h : Tower l J f g p q r)
    (hl : 1 ≤ l) (j : ∀ u, K u = l*J (l*u)) :
    Tower 1 K (scale l f) (scale l g) (scale l p) (scale l q) (scale l r) :=
  ⟨h.zero.scale_link hl j,h.one.scale_link hl j,h.two.scale_link hl j,h.three.scale_link hl j,
    by rw [scale,mul_one,h.first_end],by rw [scale,mul_one,h.third_end]⟩

end Arc
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Arc.Tower.scaled
