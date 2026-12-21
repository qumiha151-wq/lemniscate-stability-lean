import LengthGrowth.TwoEnds.FreeGap
import LengthGrowth.ActualFlow.JoinStrong

/-! # One outward interval with neither a parity constraint nor a prescribed length on the other side -/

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

structure SideWindows (l w : ℝ) where
  R : Reflect (lengthAt l w)
  d : Cuts (lengthAt l w) l w
  b : Localized (lengthAt l w) freeDomain
  e : Localized (lengthAt l w) evenDomain
  gap : Gap (lengthAt l w)
  inner : LocalError freeDomain (lengthAt l w) l w (-w)
  outer : LocalError evenDomain (lengthAt l w) l w 0

theorem side_windows (hl : 1 ≤ l) (hw : 0 ≤ w) : Nonempty (SideWindows l w) := by
  have hc := length_cont l w
  have hL (t) := hl.trans (length_min hw l t)
  obtain ⟨R⟩ := reflect hc
  obtain ⟨d⟩ := cuts hc hl (length_min hw l) w
  obtain ⟨b⟩ := localized freeDomain hc hL
  obtain ⟨e⟩ := localized evenDomain hc hL
  obtain ⟨g⟩ := gap_mult hc hL
  obtain ⟨i⟩ := local_error freeDomain hc hl (length_min hw l) w (-w)
  obtain ⟨o⟩ := local_error evenDomain hc hl (length_min hw l) w 0
  exact ⟨R,d,b,e,g,i,o⟩

namespace SideWindows
variable (P : SideWindows l w) (T : Free →L[ℂ] H)

def error : (Time Free × Time E) →L[ℂ] Forcing :=
  P.inner.T.coprod (P.R.T.comp P.outer.T) +
    (movingGap T P.gap).comp (ContinuousLinearMap.fst ℂ _ _)

theorem error_eq (p : Time Free) (u : Time E) :
    P.error T (p,u) = P.inner.T p + P.R.T (P.outer.T u) + movingGap T P.gap p := rfl

theorem error_bound (hl : 1 ≤ l) :
    ‖P.error T‖ ≤ (cost w (-w) + cost w 0) / l + ‖movingGap T P.gap‖ := by
  have hp : 0 < l := zero_lt_one.trans_le hl
  have c := div_nonneg (cost_nonneg w (-w)) hp.le
  have d := div_nonneg (cost_nonneg w 0) hp.le
  apply ContinuousLinearMap.opNorm_le_bound _ (by rw [add_div]; positivity)
  rintro ⟨p,u⟩
  have i := (P.inner.T.le_of_opNorm_le P.inner.norm p).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le (p,u)) c)
  have o : ‖P.R.T (P.outer.T u)‖ ≤ cost w 0 / l * ‖(p,u)‖ := by
    refine (P.R.T.le_of_opNorm_le P.R.bound (P.outer.T u)).trans ?_
    rw [one_mul]
    exact (P.outer.T.le_of_opNorm_le P.outer.norm u).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le (p,u)) d)
  have g := ((movingGap T P.gap).le_opNorm p).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le (p,u)) (norm_nonneg _))
  rw [error_eq,add_div,add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add i o)) g)

end SideWindows

theorem side_error_small {T : Free →L[ℂ] H} (h : IsCompactOperator T)
    (hw : 0 ≤ w) {ε : ℝ} (e : 0 < ε) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ l ≥ N, ∀ P : SideWindows l w, ‖P.error T‖ ≤ ε := by
  obtain ⟨n,k,hg⟩ := movingGap_small T h (show 0 < ε/2 by linarith)
  let C := cost w (-w) + cost w 0
  refine ⟨max n (C/(ε/2)),k.trans (le_max_left _ _),fun l hl P => ?_⟩
  have h₀ := (le_max_left _ _).trans hl
  have h₁ := k.trans h₀
  have z : C/l ≤ ε/2 := by
    rw [div_le_iff₀ (zero_lt_one.trans_le h₁),mul_comm]
    exact (div_le_iff₀ (by linarith : 0 < ε/2)).mp ((le_max_right _ _).trans hl)
  exact (P.error_bound T h₁).trans ((add_le_add z
    (hg (fun t => h₀.trans (length_min hw l t)) P.gap)).trans_eq (add_halves ε))

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.side_windows
#print axioms LengthGrowth.TwoEnds.SideWindows.error_bound
#print axioms LengthGrowth.TwoEnds.side_error_small
