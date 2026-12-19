import SolitonClassification.Limits.MinimumBending

/-! # Energy convergence forced by extremal length -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem mass_equal {Y W : ℝ → ℂ} (a : Trace Y W) (b : Straight Y W) (c : recovery Y W) :
    mass W (-halfTime+minLength)-mass W (-halfTime)=minEnergy := by
  have k : -halfTime≤halfTime := by linarith [half_pos]
  have g : mass W halfTime-polynomial halfTime=mass W (-halfTime)-polynomial (-halfTime) := by
    refine zero_derivative (f:=mass W-polynomial) (convex_Icc (-halfTime) halfTime)
      (left_mem_Icc.mpr k) (right_mem_Icc.mpr k) ?_
    intro t i
    have u := (b.2.2.2 t i).2
    have j : 0 ≤ 1-(omega0*t)^2 := by
      have v := omega0_pos
      have w : omega0*halfTime=1 := mul_div_cancel₀ _ v.ne'
      have e : -1≤omega0*t := by linarith [mul_le_mul_of_nonneg_left i.1 v.le]
      have l : omega0*t≤1 := by linarith [mul_le_mul_of_nonneg_left i.2 v.le]
      nlinarith
    apply ((a.mass_d t).sub (polynomial_d t)).congr_deriv
    rw [u,norm_mul,a.peak,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg j,sub_self]
  have z : halfTime≤halfTime+2*D := by linarith [D_pos]
  have h : mass W (halfTime+2*D)=mass W halfTime := by
    refine zero_derivative (convex_Icc _ _) (left_mem_Icc.mpr z) (right_mem_Icc.mpr z) ?_
    intro t i
    apply (a.mass_d t).congr_deriv
    rw [(c t i).2,norm_zero,mul_zero]
  rw [show -halfTime+minLength =halfTime+2*D by unfold minLength;ring,h]
  linarith [polynomial_total]

theorem tendsto_via_subsequences {E : Type} [TopologicalSpace E] {f : ℕ → E} {e : E}
    (g : ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ∃ v : ℕ → ℕ,
      Tendsto (fun n => f (u (v n))) atTop (𝓝 e)) : Tendsto f atTop (𝓝 e) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro U h
  by_contra k
  rw [not_eventually,frequently_atTop] at k
  choose u w i using k
  obtain ⟨v,j⟩ := g u (tendsto_atTop_mono w tendsto_id)
  obtain ⟨n,o⟩ := (j.eventually h).exists
  exact i _ o

theorem shortest_energy {p : ℕ → Profile} (h : Tendsto (fun n => (p n).H) atTop atTop)
    (l : Tendsto (fun n => (p n).length) atTop (𝓝 minLength)) :
    Tendsto (fun n => (p n).energy) atTop (𝓝 minEnergy) := by
  apply tendsto_via_subsequences
  intro u i
  obtain ⟨φ,j,Y,W,a⟩ := Profile.compact (p:=p ∘ u) (h.comp i)
  have v := l.comp (i.comp j.tendsto_atTop)
  obtain ⟨b,c⟩ := shortest_limit a v
  refine ⟨φ,?_⟩
  rw [←mass_equal (Profile.trace a) b c]
  exact ((Profile.moving a (v.const_add (-halfTime))).sub
    (Profile.primitive_limit a (-halfTime))).congr fun n => (p (u (φ n))).integral _

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.mass_equal
#print axioms ClosedSimilarity.Limits.shortest_energy
