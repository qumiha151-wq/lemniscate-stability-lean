import SolitonClassification.Reflection.ShootingInverse

/-! # Simultaneous shooting with a free sequence of targets -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Shooting
open Family.Pointwise
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set (Z × ℝ)} {F : Z × ℝ → Data ℝ} {a : Z} {b : ℝ}

variable [CompleteSpace Z]

theorem targets (i : IsOpen U) (s : ContDiffOn ℝ ∞ F U) (h : (a,b)∈U)
    (d : slope F a b ⊤≠0) (r : ℝ) (j : 0<r) :
    ∃ (N : ℕ) (ρ : Data Index) (g : Base Z → Data ℝ),
      (∀ n : Index, (N:Index)≤n → ρ n=n) ∧
      ∀ᶠ u in 𝓝 (a,(F (a,b)).comp ρ), ContDiffAt ℝ ∞ g u ∧
        ∀ n : Index, (u.1,g u n)∈U ∧ g u n∈Metric.ball b r ∧ F (u.1,g u n) (ρ n)=u.2 n := by
  obtain ⟨N,k⟩ := tail ((slope F a b).continuous.continuousAt.eventually_ne d)
  let ρ : Data Index := ⟨fun n => max (N:Index) n,continuous_const.max continuous_id'⟩
  have y := start_ok (F:=F) h ρ
  have e : equation ρ F (start ρ F a b)=0 := by
    ext n
    rw [equation_value ρ y s.continuousOn]
    exact sub_self _
  obtain ⟨g,l,f,_⟩ := implicit_near (a:=(a,(F (a,b)).comp ρ)) (z:=constant b)
    (start_regular i s h ρ (fun n => k _ (le_max_left _ _)))
  let p := (a,(F (a,b)).comp ρ)
  have t : Tendsto (fun u => (u,g u)) (𝓝 p) (𝓝 (start ρ F a b)) := by
    change Tendsto _ _ (𝓝 (p,constant b))
    rw [←l]
    exact tendsto_id.prodMk_nhds f.self_of_nhds.1.continuousAt
  refine ⟨N,ρ,g,fun _ m => max_eq_right m,?_⟩
  have v := ((pack (Z:=Z)).continuous.tendsto _).comp t
  have m : Tendsto g (𝓝 p) (𝓝 (constant b)) := l ▸ f.self_of_nhds.1.continuousAt
  filter_upwards [f,v.eventually ((domain_open i).mem_nhds y),
    m.eventually (Metric.ball_mem_nhds _ j)] with u a1 a2 a3
  refine ⟨a1.1,fun n => ⟨a2 (mem_range_self n),?_,?_⟩⟩
  · simp only [Metric.mem_ball,dist_eq_norm] at a3 ⊢
    exact lt_of_le_of_lt ((g u-constant b).norm_coe_le_norm n) a3
  have z := congrArg (fun v : Data ℝ => v n) (a1.2.trans e)
  exact sub_eq_zero.mp ((equation_value ρ a2 s.continuousOn n).symm.trans z)

end Shooting

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Shooting.targets
