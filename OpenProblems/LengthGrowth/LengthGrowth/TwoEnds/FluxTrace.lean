import LengthGrowth.TwoEnds.FluxIdentity

/-! # The linear endpoint functional evaluated on continuous weak traces -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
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


namespace Chart
variable {b j z r : ℝ} {K V W : ℝ → ℝ}

theorem primitive_real (h : ContDiff ℝ ∞ K) (p : OnArm l d) (hl : 0 ≤ l) :
    (primitivePart K d l).re =
      ∫ r in (0:ℝ)..l, (deriv (deriv K) r + K r^3) * row d 0 r := by
  have u := (contDiff_infty_iff_deriv.mp h).2
  have v := (contDiff_infty_iff_deriv.mp u).2
  let F := fun r => Complex.ofReal (deriv (deriv K) r + K r^3)
  have f : Continuous F := Complex.continuous_ofReal.comp (v.continuous.add (h.continuous.pow 3))
  have e := (interval_L2 (Lp.memLp (d 0)) le_rfl hl).1.continuousOn_mul f.continuousOn
  have k (r : ℝ) : (bulk (sample K r) : ℂ) = F r := by
    rw [bulk,(sample_entries K r).1,(sample_entries K r).2.2.1]
  simp_rw [primitivePart,k]
  refine Eq.trans (Complex.reCLM.intervalIntegral_comp_comm e).symm ?_
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hl]
  filter_upwards [p.1 0] with r hr
  change (F r * d 0 r).re = _
  change row d 0 r = (d 0 r).re at hr
  simp only [F,hr,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem endpoint (a : Profile) (p : OnArm l d) (hl : 1 ≤ l) (c : ℝ) :
    linearPart (truncated a l) (fun s => c * row d 0 s) (fun s => c * row d 1 s) l =
      -c * (gamma a l d).re := by
  have j (r : ℝ) :
      (deriv (deriv (truncated a l)) r + truncated a l r^3)*(c * row d 0 r) =
      c*((deriv (deriv (truncated a l)) r + truncated a l r^3)*row d 0 r) := by ring
  simp only [linearPart,gamma,Complex.add_re,Complex.re_ofNat,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.im_ofNat,
    primitive_real (truncated_smooth a l) p (zero_le_one.trans hl),j,
    intervalIntegral.integral_const_mul,p.2,truncated_endpoint a hl,
    (truncation_germ a hl).deriv_eq,a.k_first,row_center]
  ring

end Chart
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Chart.primitive_real
#print axioms LengthGrowth.TwoEnds.Motion.Chart.endpoint
