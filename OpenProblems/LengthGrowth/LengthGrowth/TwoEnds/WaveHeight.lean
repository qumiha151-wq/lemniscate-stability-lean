import LengthGrowth.TwoEnds.PulseSupport

/-! # Weighted slice norms with uniform exponential headroom -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

variable {w η A B M N : ℝ} {ψ φ : ℝ → ℝ}

variable {P : Loads → PairFields → Prop}

variable {S : Loads →L[ℝ] PairFields}
variable (p : Side a l D) (q : Side a m D)

variable (W : Pulses l M N a.w η)

variable {i : ℕ} {t x : ℝ} {z : Targets}

theorem scaled_endNorm {f : ℝ → ℝ} {u : H} {L : ℝ}
    (e : ⇑u =ᵐ[half] fun x => ((exp t * f x : ℝ) : ℂ))
    (s : ∀ x, L ≤ x → exp t * f x = 0) :
    ‖u‖ = exp t * endNorm L f := by
  rw [← Real.sqrt_sq (norm_nonneg u),Cut.half_energy]
  have eq : (∫ x, ‖u x‖ ^ 2 ∂half) = ∫ x, (exp t * f x)^2 ∂half := by
    apply integral_congr_ae
    filter_upwards [e] with x hx
    rw [hx,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [eq, ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := Iio L),Cut.restrict_arm]
  · simp_rw [mul_pow]
    rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (exp_pos _).le]
    rfl
  · filter_upwards with x
    intro h
    rw [s x (le_of_not_gt h),zero_pow (by decide : 2 ≠ 0)]

theorem wave_height (hl : 1 ≤ l) (hw : 0 ≤ a.w) (hu : a.w ≤ 1)
    (b : 0 ≤ M) (c : 0 ≤ N) (hi : i ≤ 4) (ht : 0 ≤ t) {u : H}
    (e : ⇑u =ᵐ[half] fun x => (wave p W z i t x : ℂ)) :
    ‖u‖ ≤ height D M N * (‖z‖ / sqrt l) * exp ((η-1/8)*t) := by
  have hh := center_bound hl p.sensor.size p.sensor.circle
  have hm : M+(1+|p.offset|)*N ≤ height D M N :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) c)
  unfold wave at e
  rw [scaled_endNorm e (L := lengthAt l a.w t)
    (fun _ h => wave_zero p W hl hw _ _ ht (.inr h))]
  have h := (wave_strong W hl hw hu).mode_bound hl hw le_rfl b c p.offset z ht i hi
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_
  rw [mul_left_comm,← exp_add,show η*t + -(1/8)*t = (η-1/8)*t by ring]
  gcongr

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.scaled_endNorm
#print axioms LengthGrowth.TwoEnds.Closing.wave_height
