import LengthGrowth.TwoEnds.TruncatedInverse

/-! # Reality of interval integrals and unrestricted low traces by complex conjugation -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Cut
variable {M : ArmModel a}

def RealOnHalf (f : ℝ → ℂ) : Prop := ∀ᵐ x ∂half, conj (f x) = f x

theorem RealOnHalf.integral {f : ℝ → ℂ} (h : RealOnHalf f) {s : ℝ} (hs : 0 ≤ s) :
    conj (∫ x in (0:ℝ)..s, f x) = ∫ x in (0:ℝ)..s, f x := by
  rw [intervalIntegral.integral_of_le hs,← integral_conj]
  exact integral_congr_ae (ae_mono (Measure.restrict_mono (fun _ hx => hx.1) le_rfl) h)

theorem RealOnHalf.tag {d : LowJet} (h : ∀ i, RealOnHalf (d i)) :
    conj (TwoEnds.tag d) = TwoEnds.tag d := by
  change conj (rep (d 0) (d 1) 0) = rep (d 0) (d 1) 0
  rw [rep,prim,intervalIntegral.integral_same,add_zero]
  apply RealOnHalf.integral _ zero_le_one
  filter_upwards [h 0,half_pos] with x hx hp
  rw [map_sub,hx]
  exact congrArg (fun y => d 0 x - y) ((h 1).integral hp.le)

theorem RealOnHalf.weighted {g : H} (h : RealOnHalf g) (b : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    conj (∫ x in (0:ℝ)..s, (b x : ℂ) * g x) = ∫ x in (0:ℝ)..s, (b x : ℂ) * g x := by
  apply RealOnHalf.integral _ hs
  filter_upwards [h] with x hx
  rw [map_mul,Complex.conj_ofReal,hx]

theorem real_exact {d : LowJet} (h : ∀ i, RealOnHalf (d i)) (a : Profile) (A : ℝ) :
    ∀ᵐ x ∂half, conj (exactPart a A d x) = exactPart a A d x := by
  filter_upwards [ae_all_iff.mpr h,half_pos] with x hx hp
  have e : conj (primitivePart (truncated a A) d x) = primitivePart (truncated a A) d x :=
    RealOnHalf.weighted (h 0) (fun y => bulk (sample (truncated a A) y)) hp.le
  simp only [exactPart,Cut.row,map_add,map_mul,map_neg,map_ofNat,Complex.conj_ofReal,hx,e,
    RealOnHalf.tag h]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.RealOnHalf.tag
#print axioms LengthGrowth.TwoEnds.real_exact
