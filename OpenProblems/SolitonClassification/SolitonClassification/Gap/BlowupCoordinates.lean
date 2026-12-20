import SolitonClassification.Gap.AngularDrift

/-! # Bounded coordinates at an arbitrary observation point -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

open Exponential
namespace Support
variable (s : Support)


def q (t : ℝ) := s.ν/s.rad t
def rX (t : ℝ) := s.rad t*s.A.x t
def rY (t : ℝ) := s.rad t*s.A.y t
theorem qp (t : ℝ) : 0<s.q t := div_pos s.νp (s.rp _)
theorem q_le (t : ℝ) : s.q t≤1 := (div_le_one (s.rp _)).mpr (s.low _)
theorem rq (t : ℝ) : s.rad t*s.q t=s.ν := mul_div_cancel₀ _ (s.rp _).ne'

theorem scaled_y (t : ℝ) : s.rY t=s.j t*s.q t := by
  have h := s.rp t
  have u := s.νp
  rw [rY,j,q,←s.eq]
  field_simp

theorem scaled_energy (t : ℝ) :
    s.rX t^2+s.rY t^2+3*γ*s.rad t^2=s.energy t := by
  rw [rX,rY,energy,←s.eq]
  ring

theorem scaled_close {u v t : ℝ} (h : |u-v|≤s.err t*s.height t) :
    |s.ν*u-s.q t*(s.rad t*v)| ≤ s.cap*ceiling := by
  rw [←mul_assoc,mul_comm (s.q t),s.rq,←mul_sub,abs_mul,abs_of_pos s.νp]
  apply (mul_le_mul_of_nonneg_left h s.νp.le).trans
  rw [mul_left_comm]
  exact mul_le_mul (s.err_le _) (s.vh _) (mul_pos s.νp (s.hp _)).le s.cap_pos.le

end Support

structure Spot (s : ℕ → Support) (t : ℕ → ℝ) where
  R : ℝ
  Q : ℝ
  X : ℝ
  Y : ℝ
  radius : Tendsto (fun n => (s n).rad (t n)) atTop (𝓝 R)
  zoom : Tendsto (fun n => (s n).q (t n)) atTop (𝓝 Q)
  loadX : Tendsto (fun n => (s n).rX (t n)) atTop (𝓝 X)
  loadY : Tendsto (fun n => (s n).rY (t n)) atTop (𝓝 Y)

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.scaled_energy
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.scaled_close
