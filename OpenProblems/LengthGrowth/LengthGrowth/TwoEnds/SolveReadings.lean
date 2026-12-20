import LengthGrowth.TwoEnds.RightInverse
import LengthGrowth.ActualFlow.ArcSmall

/-! # Exact nonlinear inversion of the two endpoint readings using a single scalar correction -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows LengthGrowth.RotatingFront.Rows.Join

open Real

variable {a : Profile} {M L R : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

open LengthGrowth.Inflections

open Corrector

variable {D C B N : ℝ} {w v : ℝ → ℝ}

variable {A : ℝ} {T : ℝ × ℝ → ℝ → ℝ}

theorem ControlPair.mass (h : ControlPair L A k T) (l : 1 ≤ L) (z : ℝ × ℝ) :
    massNorm L (T z) ≤ A*‖z‖ := by
  have p := zero_lt_one.trans_le l
  have i : IntervalIntegrable (fun _ => A*‖z‖*L⁻¹) volume 0 L := intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on p.le
    ((h.smooth z).continuous.abs.intervalIntegrable 0 L) i ?_).trans_eq ?_
  · intro x _
    simpa only [iteratedDeriv_zero] using h.jets z x 0 (by norm_num)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  field_simp

theorem ControlPair.inverse (h : ControlPair L A k T) (l : 1 ≤ L)
    (c : Continuous k) (p : 0 < A) {z : ℝ × ℝ} (d : ‖z‖ ≤ radius A/L) :
    ∃ y : ℝ × ℝ, ‖y‖ ≤ 2*‖z‖ ∧ readings L (k+T y) = readings L k + z := by
  let I : Input := (0,z)
  have j : magnitude L I = ‖z‖ := by simp [magnitude,I]
  have b (J : Input) : massNorm L (T J.2) ≤ A * magnitude L J :=
    (h.mass l _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity : 0 ≤ √L * ‖J.1‖)) p.le)
  have u := small_position l c p (fun J => T J.2)
    (fun J => (h.smooth _).continuous.intervalIntegrable 0 L) b
    (fun U V => by rw [h.sub]; exact b (U-V))
  obtain ⟨s,i,r⟩ := u.root I (j.trans_le d)
  have m := magnitude_adj L I s
  rw [j] at m i
  have e : magnitude L (adjust I s) = ‖z+(0,s)‖ := by simp [magnitude,I,adjust]
  have y := exact_position l c ((h.smooth _).continuous.intervalIntegrable _ _)
    (h:=z) (s:=s) (h.columns (z+(0,s))) r
  exact ⟨z+(0,s),by linarith,Prod.ext y.1 y.2⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.ControlPair.mass
#print axioms LengthGrowth.TwoEnds.ControlPair.inverse
