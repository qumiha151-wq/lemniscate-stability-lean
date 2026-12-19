import SolitonClassification.Limits.PassagePhase

/-! # First, second and third moments of the normalized radii -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def radiiMoment (Y W : ℝ → ℂ) (s t : ℝ) (k : ℕ) :=
  ∑' c : marks Y W s t, radius W c^k

structure Moments (Y W : ℝ → ℂ) (s t : ℝ) : Prop where
  duration : t-s = volume.real (Ioc s t ∩ residual Y W) +
    2*halfTime*radiiMoment Y W s t 1 + variationOnFromTo (reach Y W) univ s t
  phase : (∫ x in s..t, radius W x)=π/(2*omega0)*radiiMoment Y W s t 2
  energy : (∫ x in s..t, γ*‖W x‖)=minEnergy*radiiMoment Y W s t 3
  finite : ∀ k : ℕ, 1≤k → Summable (fun c : marks Y W s t => radius W c^k)

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem moments (l : s≤t) (p : W s=0) (q : W t=0) : Moments Y W s t := by
  obtain ⟨k,m⟩ := a.sum_length l p q
  refine ⟨by simpa only [radiiMoment,pow_one] using m,?_,?_,?_⟩
  · have j := a.passage_sum l p q (f:=radius W) a.wc.norm.sqrt
      (fun x i => by simp [radius,i])
    have b := j.congr_fun (g:=fun c : marks Y W s t => π/(2*omega0)*radius W c^2)
      (fun c => (a.phase_arc c.2.2).symm)
    rw [←b.tsum_eq,tsum_mul_left,radiiMoment]
  · have j := a.passage_sum l p q (a.wc.norm.const_mul γ)
      (fun x i => by simp [i])
    have b := j.congr_fun (g:=fun c : marks Y W s t => minEnergy*radius W c^3) (fun c => (a.bending c.2.2).symm)
    rw [←b.tsum_eq,tsum_mul_left,radiiMoment]
  · intro n hn
    refine Summable.of_nonneg_of_le (fun c => (pow_pos (radius_pos c.2.2.2) n).le) ?_ k
    intro c
    have h : radius W c≤1 := Real.sqrt_le_one.mpr (a.cap _)
    exact (pow_le_pow_of_le_one (radius_pos c.2.2.2).le h hn).trans_eq (pow_one _)

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.moments
