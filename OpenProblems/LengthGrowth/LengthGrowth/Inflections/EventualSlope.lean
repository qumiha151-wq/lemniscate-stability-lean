import LengthGrowth.Inflections.CoreDerivative

/-! # The fixed-core derivative error tends to zero for every admissible load -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open Edge Matching Quarter Corrector

variable {a : Profile} {R D η K M N J ρ F T : ℝ} {g : Forcing}
variable (S : ReadFamily a R D η K M N J ρ F T)

theorem slope_small (h : readBall a R D η K M N J ρ g) (hw : 0 < a.w) :
    ∀ᶠ t in atTop, let l := actualQuarter a R (S.offset g) t
      400 ≤ l ∧ ∀ s ∈ Icc (0:ℝ) 48, |S.unitJet g t 1 (s/l) / l - a.p s| ≤ 1/100 := by
  obtain ⟨B,k⟩ := derivative_decay S h
  have v := reference_limit (a:=a) (R:=R)
  have w := Winding.error_decay S.domain.weight v B
  filter_upwards [eventually_ge_atTop (0:ℝ),(Winding.length_top hw v).eventually
    (eventually_ge_atTop 401),w.1.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/200))]
    with t ht hL e
  let l := actualQuarter a R (S.offset g) t
  let L := lengthAt R a.w t
  have p : 401 ≤ L := hL
  have r : 400 ≤ l := by
    change 400 ≤ L+S.offset g t
    linarith [(abs_le.mp ((S.law h).small t)).1]
  have u : 0 < l := by linarith
  refine ⟨r,?_⟩
  intro s i
  have q : s/l ≤ 1 := (div_le_one u).mpr (by linarith [i.2])
  have m := k t ht (L*(s/l)) ⟨mul_nonneg (by linarith) (div_nonneg i.1 u.le),
    mul_le_of_le_one_right (by linarith) q⟩
  have z : |L/l| ≤ 2 := by
    rw [abs_of_nonneg (div_nonneg (by linarith) u.le),div_le_iff₀ u]
    change L ≤ 2*(L+S.offset g t)
    linarith [(abs_le.mp ((S.law h).small t)).1]
  rw [physical_deriv S r i,abs_mul]
  apply (mul_le_mul z m (abs_nonneg _) (by norm_num)).trans
  change L*(B*Real.exp (-η*t)) < 1/200 at e
  linarith

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.slope_small
