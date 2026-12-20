import SolitonClassification.Reflection.RealEndSeries

/-! # Analytic normalization at the limiting period angle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

def delta (v : State) := 2*v.2.1.2/π-1
def divFactor (p : End × ℝ) := π*reg p.1.2.2.1.2*(-p.2)
def normalized (p : End × ℝ) :=
  (2*p.1.1/period)^2*(p.1.2.2.2/divFactor p)

theorem divFactor_cd : ContDiff ℝ ∞ divFactor :=
  (contDiff_const.mul (reg_cd.comp contDiff_fst.snd.snd.fst.snd)).mul contDiff_snd.neg

theorem normalized_cd {p : End × ℝ} (h : 0<divFactor p) :
    ContDiffAt ℝ ∞ normalized p := by
  have i := divFactor_cd.contDiffAt (x:=p)
  exact (((contDiffAt_const.mul contDiffAt_fst.fst).div_const _).pow 2).mul
    (contDiffAt_fst.snd.snd.snd.div i h.ne')

def fromEllipse (t : ℝ) : End := (quarterMass t,far t)
def fromSeries (t : ℝ) : End × ℝ := (fromEllipse t,realSeries (fromEllipse t) ⊤)

theorem divFactor_top {t : ℝ} (d : 0<t) :
    divFactor (fromSeries t)=π*(3*γ*(1-t^2)) := by
  rw [fromSeries,fromEllipse,divFactor,far_coefficient d]
  change π*reg (π/2)*(- -(3*γ*(1-t^2)))=_
  rw [reg_quarter,mul_one,neg_neg]

theorem divFactor_pos {t : ℝ} (d : t∈Ioo (0:ℝ) 1) : 0<divFactor (fromSeries t) := by
  rw [divFactor_top d.1]
  have p := sub_pos.mpr (pow_lt_one₀ d.1.le d.2 (by decide : (2:ℕ)≠0))
  have := γ_pos
  positivity

theorem normalized_top {t : ℝ} (d : t∈Ioo (0:ℝ) 1) : normalized (fromSeries t)=angle t := by
  rw [normalized,divFactor_top d.1]
  exact angle_coefficient d

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.normalized_cd
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.normalized_top
