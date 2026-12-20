import SolitonClassification.Limits.CircularExtraction

/-! # Convergence of the actual angular multiplier along the full sequence -/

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

theorem via_extraction {α : Type} {l : Filter α} {f : ℕ → α}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto ((f ∘ φ) ∘ ψ) atTop l) :
    Tendsto f atTop l := by
  intro s i
  change ∀ᶠ n in atTop, f n∈s
  by_contra a
  obtain ⟨φ,j,k⟩ := extraction_of_frequently_atTop (not_eventually.mp a)
  obtain ⟨ψ,_,t⟩ := h φ j
  obtain ⟨n,b⟩ := (t.eventually i).exists
  exact k (ψ n) b

theorem circular_law {q L : ℝ} {r : ℕ → ℝ} {f : ℕ → ℝ → State} {k : ℕ → ℕ}
    {p : ℕ → Forcing} (s : q^2=3*γ) (h : Tendsto r atTop atTop) (v : Near f (circle q))
    (a : ∀ n, Multiple (r n) (f n) (k n))
    (l : Tendsto (fun n => span (r n) (k n)) atTop (𝓝 L))
    (e : Tendsto p atTop (𝓝 0))
    {M : ℕ → ℂ} {α : ℕ → ℝ}
    (m : ∀ n, Sample q (r n) (span (r n) (k n)) (p n) (f n) (M n) (α n))
    (b : ∀ n, Sample q (r n) (span (r n) (k n)) (p n) (advance (r n) (f n)) (M n) (α n)) :
    Tendsto α atTop (𝓝 (heading q L)) ∧
    Tendsto M atTop (𝓝 ((L:ℂ)*factor q/(2*(q:ℂ)*Complex.I))) := by
  constructor
  · have i := turn_limit h (fun n => (m n).continuous) (track_limit e v) L
    exact (i.comp (tendsto_id.prodMk l)).congr fun n => (m n).finalAngle
  apply via_extraction
  intro φ i
  exact extract_quotient (r:=r ∘ φ) (f:=f ∘ φ) (k:=k ∘ φ) (α:=α ∘ φ)
    s (h.comp i.tendsto_atTop) (fun ε d => i.tendsto_atTop.eventually (v ε d))
    (fun n => a (φ n)) (l.comp i.tendsto_atTop) (e.comp i.tendsto_atTop)
    (fun n => m (φ n)) (fun n => b (φ n))

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.via_extraction
#print axioms ClosedSimilarity.Limits.Selected.Response.circular_law
