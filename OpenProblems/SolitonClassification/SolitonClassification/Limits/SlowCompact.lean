import SolitonClassification.Limits.CompactFamily
import SolitonClassification.Limits.SlowLimit

/-! # Subsequence extraction for the measured position and stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem continuous_of_focus {E : Type} [MetricSpace E] {f : ℕ × ℝ → E} {F : ℝ → E}
    (a : ∀ x, Tendsto f (focus x) (𝓝 (F x))) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε p
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (a x) (ε/2) (by positivity))
  filter_upwards [hQ] with y hy
  have z := (a y).comp (at_focus y)
  apply lt_of_le_of_lt _ (show ε/2 < ε by linarith)
  exact le_of_tendsto (z.dist tendsto_const_nhds)
    (hP.mono fun _ hn => (h hn hy).le)

structure Sized (C : ℝ) (z : Motion) : Prop where
  pos : ∀ t, ‖z.Y t‖≤C
  force : ∀ t, |z.F t|≤C
  stress : ∀ t, z.w t ≤ C

theorem Sized.lip {C : ℝ} {z : Motion} (a : Sized C z) (hc : 1≤C) (s t : ℝ) :
    dist (z.Y s,z.W s) (z.Y t,z.W t) ≤ C*dist s t := by
  rw [dist_eq_norm_sub,dist_eq_norm_sub]
  let f := fun u => (z.T u,(z.F u:ℂ)*Complex.I*z.T u)
  refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun u => (z.Y u,z.W u)) (f':=f)
    (fun u _ => ((z.dY u).prodMk (z.W_d u)).hasDerivWithinAt) ?_ (mem_univ t) (mem_univ s)
  intro u _
  dsimp only [f]
  rw [Prod.norm_def,norm_mul,norm_mul,z.unit,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,mul_one,mul_one]
  exact max_le hc (a.force u)

theorem subsequence {C : ℝ} {z : ℕ → Motion}
    (hc : 1≤C) (a : ∀ n, Sized C (z n))
    (u : Tendsto (fun n => (z n).h) atTop atTop)
    (v : Tendsto (fun n => (z n).D) atTop (𝓝 1)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y W, Convergence (z ∘ φ) Y W := by
  have b (n : ℕ) (t : ℝ) : ‖((z n).Y t,(z n).W t)‖≤C := by
    rw [Prod.norm_def]
    exact max_le ((a n).pos t) ((a n).stress t)
  obtain ⟨φ,hφ,G,d⟩ := compact_family (f:=fun n t => ((z n).Y t,(z n).W t))
    (zero_lt_one.trans_le hc) b (fun n => (a n).lip hc)
  exact ⟨φ,hφ,fun t => (G t).1,fun t => (G t).2,
    u.comp hφ.tendsto_atTop,v.comp hφ.tendsto_atTop,fun t => (continuous_fst.tendsto (G t)).comp (d t),
    fun t => (continuous_snd.tendsto (G t)).comp (d t)⟩

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.subsequence
