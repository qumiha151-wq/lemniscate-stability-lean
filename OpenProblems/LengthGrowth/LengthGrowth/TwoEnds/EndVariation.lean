import LengthGrowth.TwoEnds.EquationSix

/-! # The anchored endpoint variation in outward coordinates -/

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

def gamma (a : Profile) (A : ℝ) (d : LowJet) : ℂ :=
  (a.p 0 : ℂ) * tag d + 2 * primitivePart (truncated a A) d A

theorem primitive_end (e : Represents A d v) (u : ℝ → ℝ) (h : 0 ≤ A) :
    primitivePart u d A =
      Complex.ofReal (∫ r in (0:ℝ)..A, (deriv (deriv u) r + u r^3) * v r) := by
  rw [primitivePart,← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le h,← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := 0) (b := A))]
  have sub : volume.restrict (Ioo 0 A) ≤ half := Measure.restrict_mono (fun _ h => h.1) le_rfl
  filter_upwards [ae_mono sub e.interior,ae_restrict_mem measurableSet_Ioo] with r hr hx
  rw [(hr hx.2).1,bulk,(sample_entries u r).2.2.1,(sample_entries u r).1,Complex.ofReal_mul]

theorem gamma_end (h : Matching.Front a) (b : 1 ≤ A)
    (e : Represents A d v) (k : deriv v A = 0) :
    gamma a A d = Complex.ofReal (-anchoredVariation (truncated a A) v A) := by
  rw [gamma,e.origin,primitive_end e _ (by linarith),anchoredVariation,Quarter.variation,
    k,truncated_endpoint a b,(mixed_truncated h b).1,(truncation_germ a b).deriv_eq,a.k_first]
  push_cast
  ring

theorem agree_variation (p : Agree u v) (f : ℝ → ℝ) (hs : 0 ≤ s) :
    anchoredVariation u f s = anchoredVariation v f s := by
  have b := p 0 le_rfl
  have e := p s hs
  have r : (∫ x in (0:ℝ)..s, (deriv (deriv u) x + u x^3) * f x) =
      ∫ x in (0:ℝ)..s, (deriv (deriv v) x + v x^3) * f x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    intro x hx
    dsimp only
    rw [(p x hx.1).eq_of_nhds,(p x hx.1).deriv.deriv_eq]
  rw [anchoredVariation,anchoredVariation,Quarter.variation,Quarter.variation,
    r,b.eq_of_nhds,b.deriv_eq,e.eq_of_nhds,e.deriv_eq]

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.primitive_end
#print axioms LengthGrowth.TwoEnds.Motion.gamma_end
#print axioms LengthGrowth.TwoEnds.Motion.agree_variation
