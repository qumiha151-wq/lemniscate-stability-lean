import LengthGrowth.TwoEnds.EvenAction

/-! # One stationary profile, both actual central variations and both end solvers -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge Quarter Matching
variable {a : Profile}

variable {K : E →L[ℂ] H} {J : D →L[ℂ] H}

structure EvenRealization (a : Profile) (K : E →L[ℂ] H) : Prop where
  compact : IsCompactOperator K
  bound : LowerOrder K
  action : ∀ d, ⇑(K d) =ᵐ[half] evenDefect a d
  real : ∀ d, realH (K d) = K (realE d)

theorem EvenRealization.linear (k : EvenRealization a K) (d : E) :
    realH ((farEven a.w + K) d) = (farEven a.w + K) (realE d) := by
  change realH (farEven a.w d + K d) = farEven a.w (realE d) + K (realE d)
  rw [map_add,farEven_real,k.real]

def ActualVariation (a : Profile) (v : ℝ → ℝ) (g : H) : Prop :=
  ∀ᵐ s ∂half, HasDerivAt (fun t : ℝ => Complex.ofReal
      (anchoredB (fun r => a.k r + t * v r) s)) (g s) 0

structure CenterPair (a : Profile) (J : D →L[ℂ] H) (K : E →L[ℂ] H) : Prop where
  front : Matching.Front a
  stationary : anchoredB a.k = 0
  odd : Realization a J
  even : EvenRealization a K
  odd_deriv : ∀ {v : ℝ → ℝ} (hv : ContDiff ℝ 4 v) (m : SquareJets v)
    (p : v 0 = 0) (q : deriv (deriv v) 0 = 0),
    ActualVariation a v ((farL a.w + J) (classical v hv m p q))
  even_deriv : ∀ {v : ℝ → ℝ} (hv : ContDiff ℝ 4 v) (m : SquareJets v)
    (p : deriv v 0 = 0) (q : deriv (deriv (deriv v)) 0 = 0),
    ActualVariation a v ((farEven a.w + K) (classicalEven hv m p q))

theorem center_pair (h : Matching.Front a) :
    ∃ J K, CenterPair a J K := by
  obtain ⟨J,j⟩ := front_realization h
  obtain ⟨K,c,b,u,r⟩ := even_defect h
  exact ⟨J,K,h,(anchoredB_agrees h.origin.1).trans h.stationary,j,⟨c,b,u,r⟩,
    fun hv m p q => verify_variation a hv (odd_action h j hv m p q),
    fun hv m p q => verify_variation a hv (even_action h u hv m p q)⟩

theorem CenterPair.solvers (l : CenterPair a J K) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧
      Solves (farL a.w + J) η ∧ Solves (farEven a.w + K) η ∧ Solves evenA η := by
  have hw : |a.w| ≤ 1/8 := abs_le.mpr
    ⟨by linarith [l.front.freq.1],by linarith [l.front.freq.2]⟩
  exact common_solvers hw l.odd.compact l.odd.bound l.even.compact l.even.bound
    (real_linearization l.front l.odd) l.even.linear he

theorem profile_solvers :
    ∃ a J K, CenterPair a J K ∧ ∀ ε : ℝ, 0 < ε →
      ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧
        Solves (farL a.w + J) η ∧ Solves (farEven a.w + K) η ∧ Solves evenA η := by
  obtain ⟨a,h,_⟩ := exists_stationary_front
  obtain ⟨J,K,l⟩ := center_pair h
  exact ⟨a,J,K,l,fun _ e => l.solvers e⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.center_pair
#print axioms LengthGrowth.TwoEnds.CenterPair.solvers
#print axioms LengthGrowth.TwoEnds.profile_solvers
