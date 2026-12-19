import SolitonClassification.Limits.PrimitiveCompact
import SolitonClassification.Limits.UniformTrace

/-! # Uniform convergence of cumulative bending on every compact interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 99000

namespace ClosedSimilarity.Limits

def mass (W : ℝ → ℂ) (t : ℝ) := ∫ s in (0:ℝ)..t, γ*‖W s‖

theorem Trace.mass_d {Y W : ℝ → ℂ} (a : Trace Y W) (s : ℝ) :
    HasDerivAt (mass W) (γ*‖W s‖) s := by
  have c := a.wc.norm.const_mul γ
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem mass_zero (W : ℝ → ℂ) : mass W 0=0 := by simp [mass]

theorem Convergence.reindex {z : ℕ → Motion} {Y W : ℝ → ℂ} (a : Convergence z Y W)
    {u : ℕ → ℕ} (h : Tendsto u atTop atTop) : Convergence (z ∘ u) Y W :=
  ⟨a.fast.comp h,a.gen.comp h,fun t => (a.pos t).comp (h.prodMap tendsto_id),
    fun t => by simpa only [focus,Function.comp_def,Prod.map,id_eq] using
      (a.stress t).comp (h.prodMap (tendsto_id (x:=𝓝 t)))⟩

theorem zero_anchored {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g d : ℝ → E} (e : f 0=g 0)
    (i : ∀ t, HasDerivAt f (d t) t) (j : ∀ t, HasDerivAt g (d t) t) : f=g := by
  funext t
  have h := zero_derivative (f:=f-g) convex_univ (mem_univ 0) (mem_univ t)
    (fun x _ => ((i x).sub (j x)).congr_deriv (sub_self _))
  simpa only [Pi.sub_apply,e,sub_self,sub_eq_zero] using h

namespace Profile
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem mass_subsequence :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ t,
      Tendsto (fun n => (p (φ n)).slow.primitive t) atTop (𝓝 (mass W t)) := by
  obtain ⟨φ,i,f,g⟩ := primitives p
  have z : f 0=mass W 0 := by
    rw [mass_zero]
    exact tendsto_nhds_unique (g 0) (tendsto_const_nhds.congr fun _ =>
      (Motion.primitive_zero _).symm)
  have h := zero_anchored (d:=fun t => γ*‖W t‖) z
    (fun t => (a.reindex i.tendsto_atTop).primitive_law t g) (trace a).mass_d
  subst f
  exact ⟨φ,i,g⟩

theorem mass_compact {I : Set ℝ} (k : IsCompact I) :
    TendstoUniformlyOn (fun n => (p n).slow.primitive) (mass W) atTop I := by
  apply uniform_from_subsequences k (continuous_iff_continuousAt.mpr fun t =>
    ((trace a).mass_d t).continuousAt)
  intro u hu
  obtain ⟨v,hv,j⟩ := mass_subsequence (p:=p ∘ u) (a.reindex hu)
  refine ⟨v,hv.tendsto_atTop,fun t _ => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have e : Tendsto (fun q => dist q.2 t) (focus t) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp tendsto_snd
  have m := e.add ((tendsto_iff_dist_tendsto_zero.mp (j t)).comp
    (tendsto_fst (g:=𝓝 t)))
  rw [zero_add] at m
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) m
  exact (dist_triangle _ ((p (u (v q.1))).slow.primitive t) _).trans
    (add_le_add_left ((p (u (v q.1))).primitive_bound q.2 t) _)
end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.mass_compact
