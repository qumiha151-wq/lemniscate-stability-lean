import LengthGrowth.TwoEnds.EquationSeven

/-! # The anchored variation at all points of each weighted spatial section -/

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


namespace Chart
variable {b j z r : ℝ} {K V W : ℝ → ℝ}

theorem primitive_at (h : ContDiff ℝ ∞ K) (p : OnArm l d) (hs : s ∈ Icc 0 l) :
    (primitivePart K d s).re =
      ∫ r in (0:ℝ)..s, (deriv (deriv K) r + K r^3) * row d 0 r := by
  have u := (contDiff_infty_iff_deriv.mp h).2
  have v := (contDiff_infty_iff_deriv.mp u).2
  let F := fun r => Complex.ofReal (deriv (deriv K) r + K r^3)
  have f : Continuous F := Complex.continuous_ofReal.comp (v.continuous.add (h.continuous.pow 3))
  have e := (interval_L2 (Lp.memLp (d 0)) le_rfl hs.1).1.continuousOn_mul f.continuousOn
  have k (r : ℝ) : (bulk (sample K r) : ℂ) = F r := by
    rw [bulk,(sample_entries K r).1,(sample_entries K r).2.2.1]
  simp_rw [primitivePart,k]
  refine Eq.trans (Complex.reCLM.intervalIntegral_comp_comm e).symm ?_
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hs.1]
  filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl hs.2) le_rfl) (p.1 0)] with r hr
  change (F r * d 0 r).re = _
  change row d 0 r = (d 0 r).re at hr
  simp only [F,hr,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem linear_at (a : Profile) (p : OnArm l d) (hl : 1 ≤ l) (hs : s ∈ Icc 0 l) (c : ℝ) :
    let K := truncated a l
    linearPart K (fun r => c * row d 0 r) (fun r => c * row d 1 r) s =
      c * (-K s * row d 1 s + deriv K s * row d 0 s - a.p 0 * (tag d).re -
        2 * (primitivePart K d s).re) := by
  intro K
  have j (r : ℝ) : (deriv (deriv K) r + K r^3)*(c * row d 0 r) =
      c*((deriv (deriv K) r + K r^3)*row d 0 r) := by ring
  have v : deriv K 0 = a.p 0 := (truncation_germ a hl).deriv_eq.trans (congrFun a.k_first 0)
  simp only [linearPart,v,j,intervalIntegral.integral_const_mul,row_center,
    primitive_at (K := K) (truncated_smooth a l) p hs]
  ring

end Chart
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Chart.primitive_at
#print axioms LengthGrowth.TwoEnds.Motion.Chart.linear_at
