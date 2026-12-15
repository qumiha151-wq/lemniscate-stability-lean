import Migration.PointJet

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Finset

def turns (q : ℝ) := ∑ m ∈ range 24, ((q:ℂ)*Complex.I)^m/(m.factorial:ℂ)

theorem turns_bound {q : ℝ} (a : |q| ≤ 3) :
    |Real.cos q - (turns q).re| ≤ 1/10^10 ∧ |Real.sin q - (turns q).im| ≤ 1/10^10 := by
  let z := (q:ℂ)*Complex.I
  have hv : ‖z‖ ≤ 3 := by simpa [z] using a
  have t := Complex.exp_bound' (x:=z) (n:=24) (by norm_num; linarith only [hv])
  have b : ‖Complex.exp z - turns q‖ ≤ 1/10^10 := by
    apply t.trans
    have u := pow_le_pow_left₀ (norm_nonneg _) hv 24
    norm_num [Nat.factorial] at *
    linarith only [u]
  have c := (Complex.abs_re_le_norm _).trans b
  have d := (Complex.abs_im_le_norm _).trans b
  unfold z at c d
  rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin] at c d
  simpa only [Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_add,add_zero,zero_mul,mul_zero,mul_one,sub_zero] using And.intro c d

/-- After shifting by π/2, the only functions of the angle value itself
are replaced by a fixed polynomial of degree 23. -/
def sampleRate (f : ℝ → ℝ) :=
  let z := turns (f 0 + Real.pi/2)
  normalRate f 0 * z.im - tangentRate f 0 * z.re

theorem sample_close {f : ℝ → ℝ} {k : ℝ} (h : Square.MirrorCheck k f)
    (kp : 0 < k) (a : |f 0 + Real.pi/2| ≤ 3) :
    |liftRate f - sampleRate f| ≤ 16*k^3*(1/10^10) := by
  have u := h.drift kp 0
  rw [abs_div,abs_of_pos (pow_pos kp 3),div_le_iff₀ (pow_pos kp 3),scalarU] at u
  have v := h.first 0
  have w := h.third 0
  rw [Square.rootJet,abs_div,pow_one,abs_of_pos kp,div_le_iff₀ kp,one_mul] at v
  rw [Square.rootJet,abs_div,abs_of_pos (pow_pos kp 3),div_le_iff₀ (pow_pos kp 3)] at w
  have z : |normalRate f 0| ≤ 2*k^3 := by
    rw [normalRate,abs_neg]
    apply (abs_add_le ..).trans
    rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [w,pow_le_pow_left₀ (abs_nonneg _) v 3,pow_pos kp 3]
  obtain ⟨r,t⟩ := turns_bound a
  simp only [Real.sin_add,Real.cos_add,Real.cos_pi_div_two,Real.sin_pi_div_two,
    mul_zero,mul_one,zero_add,zero_sub] at r t
  have g : |normalRate f 0 * (Real.cos (f 0)-(turns (f 0+Real.pi/2)).im)| ≤
      2*k^3*(1/10^10) := by
    rw [abs_mul]
    exact mul_le_mul z t (abs_nonneg _) (by positivity)
  have l : |tangentRate f 0 * (-Real.sin (f 0)-(turns (f 0+Real.pi/2)).re)| ≤
      14*k^3*(1/10^10) := by
    rw [abs_mul]
    exact mul_le_mul u r (abs_nonneg _) (by positivity)
  rw [show liftRate f - sampleRate f =
    normalRate f 0 * (Real.cos (f 0)-(turns (f 0+Real.pi/2)).im) -
    tangentRate f 0 * (-Real.sin (f 0)-(turns (f 0+Real.pi/2)).re) by
      unfold liftRate sampleRate; ring]
  apply (abs_sub ..).trans
  linarith only [g,l]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.turns_bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.sample_close
