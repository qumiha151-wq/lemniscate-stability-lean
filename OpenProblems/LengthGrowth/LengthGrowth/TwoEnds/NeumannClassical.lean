import LengthGrowth.TwoEnds.NeumannSwap

/-! # Classical time derivative of curvature at every point including both endpoints -/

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

namespace Neumann


namespace Data
variable (M : Data) {ξ : ℝ}

variable {a T : ℝ} {n : ℕ}

variable {z : ℝ}

theorem Solution.integral (h : M.Solution) (hs : 0 < s) (hT : s ≤ T)
    (hz : z ∈ Icc (0:ℝ) 1) :
    M.V T z - M.V s z = ∫ r in s..T, M.rhs r z := by
  obtain ⟨U,_,hu,hp⟩ := h.primitive M hs hT
  rw [hp T (right_mem_Icc.mpr hT) z hz]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hT] at hr
  exact hu r hr z hz

theorem Solution.time (h : M.Solution) (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => M.V r z) (M.rhs t z) t := by
  have b : t ∈ Ioo (t/2) (t+1) := ⟨half_lt_self ht,lt_add_one t⟩
  obtain ⟨U,hc,hu,hp⟩ := h.primitive M (half_pos ht) (b.1.trans b.2).le
  have c := hc.uncurry_right z
  rw [← hu t (Ioo_subset_Icc_self b) z hz]
  have hd := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (t/2) t)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  apply (hd.add_const (M.V (t/2) z)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds b] with r hr
  exact sub_eq_iff_eq_add.mp (hp r (Ioo_subset_Icc_self hr) z hz)

end Data
end Neumann

namespace System
variable (D : System a n R l m η C B)

theorem Evolution.classical (e : D.Evolution x) (ht : 0 < t) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => D.V x r z)
      (Differential.generator (D.V x t z) (D.P x t z)
        ((D.data x).jet 2 t z) ((D.data x).jet 4 t z) (D.drift x t z)) t :=
  (e.fixed_interval D).time _ ht hz

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.time
#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.classical
