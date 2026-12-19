import SolitonClassification.Limits.SlowLimit

/-! # Uniform phase representation near a point of positive limiting stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {z : ℕ → Motion} {Y W : ℝ → ℂ} {x : ℝ} (a : Convergence z Y W)
include a


theorem phase_window (h : 0<‖W x‖) :
    ∃ l r, x ∈ Ioo l r ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc l r, 0<(z n).w t := by
  obtain ⟨P,hP,Q,hQ,H⟩ := eventually_prod_iff.mp (a.pos_norm h)
  obtain ⟨r,hr,qr⟩ := Metric.eventually_nhds_iff_ball.mp hQ
  refine ⟨x-r/2,x+r/2,⟨by linarith,by linarith⟩,?_⟩
  filter_upwards [hP] with n hn
  intro t ht
  refine H hn (qr t ?_)
  rw [Real.ball_eq_Ioo]
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem phase_clock (h : 0<‖W x‖) :
    ∃ c : Clock x, ∀ᶠ p in focus x, (z p.1).T p.2=(z p.1).e p.2 * wave (c.g p.1 p.2) := by
  obtain ⟨l,r,hx,u⟩ := a.phase_window h
  have v (n : ℕ) : ∃ g : ℝ → ℝ, (∀ t ∈ Icc l r, 0<(z n).w t) →
      ∀ s ∈ Icc l r, HasDerivAt g ((z n).clock s) s ∧
        (z n).T s=(z n).e s*wave (g s) := by
    by_cases i : ∀ t ∈ Icc l r, 0<(z n).w t
    · obtain ⟨g,j⟩ := (z n).lift (hx.1.trans hx.2) i
      exact ⟨g,fun _ t ht => ⟨(j t ht).1,(z n).tangent_phase (i t ht) (j t ht).2.1 (j t ht).2.2⟩⟩
    exact ⟨fun _ => 0,fun y => (i y).elim⟩
  choose g q using v
  have k : ∀ᶠ p in focus x, HasDerivAt (g p.1) ((z p.1).clock p.2) p.2 ∧
      (z p.1).T p.2=(z p.1).e p.2*wave (g p.1 p.2) :=
    eventually_prod_iff.mpr ⟨_,u,fun t => t ∈ Icc l r,Icc_mem_nhds hx.1 hx.2,
      fun {n} j {_} w => q n j _ w⟩
  exact ⟨⟨g,fun p => (z p.1).clock p.2,fun n => (z n).h,_,by positivity,a.fast,
    k.mono fun _ b => b.1,a.rate h⟩,k.mono fun _ b => b.2⟩

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.phase_clock
