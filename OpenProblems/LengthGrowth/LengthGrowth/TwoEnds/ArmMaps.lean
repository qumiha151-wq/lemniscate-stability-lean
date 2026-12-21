import LengthGrowth.TwoEnds.ArmRegular
import LengthGrowth.ActualFlow.JoinFieldBounds

/-! # Linear gluing maps and bounds independent of the position of the outer end -/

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

namespace SideWindows
variable (P : SideWindows l w)

private theorem contract {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℂ X] [NormedSpace ℂ Y] (T : X →L[ℂ] Y) (hb : ‖T‖ ≤ 1) (x : X) :
    ‖T x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using T.le_of_opNorm_le hb x

theorem space_norm
    (p : Time Free) (u : Time E) (i : Fin 5) :
    ‖P.space p u i‖ ≤ 40 * bound * (‖p‖ + ‖u‖) := by
  rw [SideWindows.space,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ((P.b.T i).le_of_opNorm_le (P.b.bound i) p) ?_)
  rw [norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact (contract P.R.T P.R.bound _).trans ((P.e.T i).le_of_opNorm_le (P.e.bound i) u)

theorem time_norm
    (ha : 1 ≤ l) (p : Time Free) (q : Time H) (u : Time E) (v : Time H) :
    ‖P.time p q u v‖ ≤ ‖q‖ + ‖v‖ + 41 * |w| * bound * (‖p‖ + ‖u‖) := by
  have hs : ‖(w:ℂ) • P.e.T 1 u‖ ≤ |w| * (40 * bound * ‖u‖) := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((P.e.T 1).le_of_opNorm_le (P.e.bound 1) u) (abs_nonneg _)
  rw [SideWindows.time]
  refine (norm_add_le _ _).trans ((add_le_add (localRate_norm P.d ha p q)
    ((contract P.R.T P.R.bound _).trans ((norm_add_le _ _).trans
      (add_le_add (localRate_norm P.d ha u v) hs)))).trans ?_)
  linarith only [mul_nonneg (mul_nonneg (abs_nonneg w) bound_nonneg) (norm_nonneg p)]

def spaceCLM
    (i : Fin 5) : (Time Free × Time E) →L[ℂ] Forcing :=
  (P.b.T i).coprod ((-1:ℂ)^i.val • P.R.T.comp (P.e.T i))

def timeCLM :
    ((Time Free × Time H) × (Time E × Time H)) →L[ℂ] Forcing :=
  (localRateCLM freeDomain P.d).coprod (P.R.T.comp (localRateCLM evenDomain P.d +
    (w:ℂ) • (P.e.T 1).comp (ContinuousLinearMap.fst ℂ (Time E) (Time H))))

theorem timeCLM_apply
    (p : Time Free) (q : Time H) (u : Time E) (v : Time H) :
    P.timeCLM ((p,q),(u,v)) = P.time p q u v := rfl

end SideWindows

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.SideWindows.timeCLM_apply
#print axioms LengthGrowth.TwoEnds.SideWindows.space_norm
#print axioms LengthGrowth.TwoEnds.SideWindows.time_norm
