import SolitonClassification.Ray.PureImages

/-! # One sequence of pairwise inequivalent primitive pure expanders with all sharp limits -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

open ShapeMoments.Shooting

def PrimitiveOne (p : Profile) : Prop :=
  p.a = 1 ∧ p.b = 0 ∧ (∀ s, p.c.positionForce s = -p.c.normalSupport s) ∧
  ContDiff ℝ ∞ p.X ∧ Function.Periodic p.X p.c.period ∧
  (∀ l : ℝ, 0 < l → Function.Periodic p.X l → p.c.period ≤ l) ∧
  p.rotation = 2*π

theorem Trip.primitive_one {L q c : ℝ} (p : Trip L q c) : PrimitiveOne p.profile := by
  unfold PrimitiveOne
  rw [p.profile_position]
  exact ⟨rfl,rfl,p.law,p.z.x.smooth,fun s => (p.closes s).2.1,
    fun _ h => p.primitive h,p.rotation⟩

theorem diameter_family :
    ∃ c : ℝ, 0 < c ∧ ∃ f : Series 1000 (1/10^13) c,
      f.Different ∧ (∀ n, PrimitiveOne (f.p n).profile) ∧
      Tendsto (fun n => (f.p n).profile.A) atTop atTop ∧
      Tendsto (fun n => (f.p n).N₀) atTop atTop ∧
      Tendsto (fun n => (f.p n).profile.length) atTop (𝓝 (2*√(3*γ)*(1+1/γ))) ∧
      Tendsto (fun n => ((f.p n).N₀ : ℝ)/(f.p n).profile.A^2) atTop (𝓝 (√(3*π/8))) ∧
      TendstoUniformlyOn (fun n => (f.p n).first) diameterLine atTop (Icc (-1) 1) ∧
      TendstoUniformlyOn (fun n => (f.p n).second) wave atTop (Icc (-1) 1) := by
  obtain ⟨c,a,⟨g⟩⟩ := series_exists (show (0:ℝ) < 1/10^13 by positivity) le_rfl
  obtain ⟨f,h,_⟩ := g.separate
  exact ⟨c,a,f,h,fun n => (f.p n).primitive_one,f.large_A,f.many_inflections,
    f.length_limit,f.sharp_ratio,f.first_limit,f.second_limit⟩

theorem primitive_expanders :
    ∃ P : ℕ → Profile, (∀ n, PrimitiveOne (P n)) ∧
      Pairwise (fun i j => ¬Related (range (P i).X) (range (P j).X)) ∧
      Tendsto (fun n => (P n).H) atTop atTop ∧
      Tendsto (fun n => (P n).length) atTop (𝓝 diameterLength) ∧
      Tendsto (fun n => (P n).periodInflections) atTop (𝓝 kappaStar) := by
  obtain ⟨c,_,f,h,g,_⟩ := diameter_family
  refine ⟨fun n => (f.p n).profile,g,?_,f.large_H,f.length_limit,f.sharp⟩
  intro i j e
  rw [Trip.profile_position,Trip.profile_position]
  exact h e

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.diameter_family
#print axioms ClosedSimilarity.Limits.Ray.primitive_expanders
