import Migration.ScalarPowers
import Migration.ScalarDigit
import Migration.ScalarExtract

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


open ExactInitial.Packed
namespace Moments

def sample (g : Table) (n : ℕ) : ℤ := digit 640 (64*n) (stats g n).1.val

def valid (g : Table) : Bool :=
  (List.range 13).all fun n => decide (4*(stats g n).1.cap < 2^640)

theorem sample_eq (g : Table) (h : valid g = true) {n : ℕ} (hn : n ≤ 12) :
    sample g n = (poly g n).1.poly.coeff (64*n) := by
  have b : 4*(stats g n).1.cap < 2^640 :=
    of_decide_eq_true (List.all_eq_true.mp h n (List.mem_range.mpr (by omega)))
  unfold sample
  rw [← stats_eq] at b ⊢
  exact digit_coeff _ _ _ (by decide) b

theorem moment (g : Table) (hg : ∀ x, g.signal (-64) x = star (g.signal (-64) x))
    (h : valid g = true) (n : ℕ) (hn : n ≤ 12) :
    average (fun x => template g x ^ n) = (sample g n:ℝ)/2^(30*n) := by
  have c := (template_cont g).pow n
  have r := Complex.ofRealCLM.intervalIntegral_comp_comm (μ:=volume)
    (a:=(0:ℝ)) (b:=period) (c.intervalIntegrable ..)
  simp only [Complex.ofRealCLM_apply,Pi.pow_apply] at r
  have e : ((average (fun x => template g x ^ n):ℝ):ℂ) =
      meanX (fun x => (((template g x)^n:ℝ):ℂ)) := by
    rw [average,Complex.ofReal_div,meanX,← r]
  simp_rw [real_power g hg n] at e
  rw [meanX,intervalIntegral.integral_div,div_right_comm] at e
  have z := pair_coeff (poly g n) (64*n)
  unfold meanX at z
  rw [z] at e
  have l := congrArg Complex.re e
  rw [sample_eq g h hn]
  change _ = ((_ : ℂ) / (2:ℂ)^(30*n)).re at l
  rw [show (2:ℂ)^(30*n) = (((2:ℝ)^(30*n):ℝ):ℂ) by push_cast; rfl,Complex.div_ofReal_re] at l
  simpa [Complex.mul_re] using l

end Moments


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Moments.sample_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Moments.moment
