import SolitonClassification.Limits.CircularQuotient

/-! # Normalized successive sections contain a convergent angular quotient -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Phased

theorem extract_quotient {q L : ℝ} {r : ℕ → ℝ} {f : ℕ → ℝ → State} {k : ℕ → ℕ}
    {p : ℕ → Forcing} (s : q^2=3*γ) (h : Tendsto r atTop atTop) (v : Near f (circle q))
    (a : ∀ n, Multiple (r n) (f n) (k n))
    (l : Tendsto (fun n => span (r n) (k n)) atTop (𝓝 L))
    (e : Tendsto p atTop (𝓝 0))
    {M : ℕ → ℂ} {α : ℕ → ℝ}
    (m : ∀ n, Sample q (r n) (span (r n) (k n)) (p n) (f n) (M n) (α n))
    (b : ∀ n, Sample q (r n) (span (r n) (k n)) (p n) (advance (r n) (f n)) (M n) (α n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (M ∘ φ) atTop (𝓝 ((L:ℂ)*factor q/(2*(q:ℂ)*Complex.I))) := by
  choose c w g using fun n => (a n).normalized
  let y n := advance (r n) (f n)
  have u : Pair r c y f (circle q) :=
    ⟨h,zero_lt_one,fun n => (a n).next,fun n => (a n).toTrajectory,
      v.shift (fun n => tick (r n)),v,w⟩
  obtain ⟨φ,i,D,t,z⟩ := u.limit_equation
  obtain ⟨j,o⟩ := separation_limit (l.comp i.tendsto_atTop) t (fun n => g (φ n))
  have d (x : ℝ) : Tendsto (fun n => Phased.gap c y f (φ n) x) atTop (𝓝 (D x)) :=
    (t x).comp (tendsto_id.prodMk tendsto_const_nhds)
  refine ⟨φ,i,?_⟩
  apply quotient (D:=D) s (u.subsequence i) _ t (l.comp i.tendsto_atTop)
    (e.comp i.tendsto_atTop) (fun n => b (φ n)) (fun n => m (φ n))
  refine ⟨j,fun x => ?_,fun x => ?_,o,z⟩
  · have r₀ := (t (x+L)).comp (tendsto_id.prodMk ((l.comp i.tendsto_atTop).const_add x))
    refine tendsto_nhds_unique r₀ ((d x).congr fun n => ?_)
    exact (((a (φ n)).next_period.sub (a _).repeats).smul (c (φ n)) x).symm
  have k : Continuous params := by unfold params;fun_prop
  exact tendsto_nhds_unique ((k.tendsto _).comp (d x))
    (tendsto_const_nhds.congr fun n => ((a (φ n)).toTrajectory.fixed_gap x (c (φ n))).symm)

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.extract_quotient
