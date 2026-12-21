import LengthGrowth.TwoEnds.WholeOperator

/-! # Diagonalization of the whole-line domain and its actual operator -/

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

/-- Odd component first. The output is ordered right, left. -/
def mix : (H × H) ≃L[ℂ] (H × H) where
  toFun p := (p.2+p.1,p.2-p.1)
  invFun q := ((2:ℂ)⁻¹ • (q.1-q.2),(2:ℂ)⁻¹ • (q.1+q.2))
  map_add' x y := by ext1 <;> simp only [Prod.fst_add,Prod.snd_add] <;> abel
  map_smul' c x := by
    apply Prod.ext
    · exact (smul_add c x.2 x.1).symm
    · exact (smul_sub c x.2 x.1).symm
  left_inv p := by
    change ((2:ℂ)⁻¹ • (p.2+p.1-(p.2-p.1)),(2:ℂ)⁻¹ • (p.2+p.1+(p.2-p.1))) = p
    rw [show p.2+p.1-(p.2-p.1) = (2:ℂ) • p.1 by rw [two_smul]; abel,
      show p.2+p.1+(p.2-p.1) = (2:ℂ) • p.2 by rw [two_smul]; abel,
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0),inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  right_inv q := by
    change ((2:ℂ)⁻¹ • (q.1+q.2) + (2:ℂ)⁻¹ • (q.1-q.2),
      (2:ℂ)⁻¹ • (q.1+q.2) - (2:ℂ)⁻¹ • (q.1-q.2)) = q
    rw [← smul_add,← smul_sub,show q.1+q.2+(q.1-q.2) = (2:ℂ) • q.1 by rw [two_smul]; abel,
      show q.1+q.2-(q.1-q.2) = (2:ℂ) • q.2 by rw [two_smul]; abel,
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0),inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def sectors : (H × H) ≃L[ℂ] Whole := mix.trans lineCoordinates

theorem sectors_apply (o e : H) : sectors (o,e) = splice (e+o,e-o) := rfl

theorem whole_sectors_iff : WholeH4 (fun i => ⇑(unite x y i)) ↔
    ∃ e : E, ∃ o : D, e.val+o.val=x ∧ e.val-o.val=y := unite_iff.trans transmits_iff

theorem diagonal (M : ArmModel a) (h : CenterPair a J K) (o : D) (e : E) :
    M.line (e.val+o.val,e.val-o.val) =
      sectors ((farL a.w + J) o,(farEven a.w + K) e) := by
  change splice (M.op (e.val+o.val),M.op (e.val-o.val)) = _
  rw [map_add,map_sub,M.even_op h.even,M.odd_op h.odd,sectors_apply]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.sectors_apply
#print axioms LengthGrowth.TwoEnds.whole_sectors_iff
#print axioms LengthGrowth.TwoEnds.diagonal
