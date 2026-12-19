import SolitonClassification.Limits.Displacement

/-! # All secondary diameters are paid for by excess period length -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem central_cut :
    leftEnd W 0= -halfTime ∧ rightEnd W 0=halfTime := by
  have i : radius W 0=1 := by rw [radius,a.peak,Real.sqrt_one]
  simp [leftEnd,rightEnd,halfSpan,i,halfTime]

theorem primary_clear {L : ℝ} :
    Ioc (-halfTime) (-halfTime+L) ∩ residual Y W =
      Ioc halfTime (-halfTime+L) ∩ residual Y W := by
  obtain ⟨u,v⟩ := a.central_cut
  apply Subset.antisymm
  · rintro x ⟨⟨i,j⟩,k⟩
    refine ⟨⟨?_,j⟩,k⟩
    by_contra! r
    have m : x∈Icc (leftEnd W 0) (rightEnd W 0) := by rw [u,v];exact ⟨i.le,r⟩
    exact (amp a.center).ne' ((a.reach_eq a.center m).symm.trans ((reach_zero_iff Y W x).mpr k))
  rintro x ⟨⟨i,j⟩,k⟩
  exact ⟨⟨by linarith [half_pos],j⟩,k⟩

theorem return_data {L : ℝ} (g : ClosedTrace Y W L) :
    halfTime< -halfTime+L ∧ W halfTime=0 ∧ W (-halfTime+L)=0 ∧
      dist (Y halfTime) (Y (-halfTime+L))=2*D := by
  have h := a.straight a.origin
  obtain ⟨u,v⟩ := a.central_cut
  have k := (a.endpoints a.center).2.2
  rw [u,v] at k
  rw [g.wp]
  exact ⟨by linarith [g.room h],k.2,k.1,g.ends_distance h⟩

theorem period_deficit {L : ℝ} (g : ClosedTrace Y W L) :
    volume.real (Ioc (-halfTime) (-halfTime+L) ∩ residual Y W) +
      (1-γ)*(2*halfTime*radiiMoment Y W halfTime (-halfTime+L) 1) ≤ L-minLength := by
  obtain ⟨l,p,q,d⟩ := a.return_data g
  have h := a.deficit l.le
  have j := (a.duration_series p q).tsum_eq
  rw [tsum_mul_left] at j
  rw [d,←j] at h
  simp only [a.primary_clear,radiiMoment,pow_one,minLength]
  linarith

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.return_data
#print axioms ClosedSimilarity.Limits.Chain.period_deficit
