import Migration.Carrier.Evolution.Duhamel

/-! # An interval interchange lemma with a summable uniform envelope, and its use before imposing sign conditions -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d : ℝ} {c : ℝ × ℝ → ℝ} {s t r x : ℝ} {σ ν : ℝ}
variable {a b : ℝ} {n : ℤ} {f : ℝ → ℂ}

theorem integrate_series {I E : Type*} [Countable I] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : I → ℝ → E} {g : ℝ → E} {M : I → ℝ}
    (r : ∀ i, Continuous (G i)) (m : Summable M)
    (h : ∀ i, ∀ t ∈ uIcc a b, ‖G i t‖ ≤ M i)
    (l : ∀ t ∈ uIcc a b, HasSum (fun i => G i t) (g t)) :
    HasSum (fun i => ∫ t in a..b, G i t) (∫ t in a..b, g t) :=
  intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ => M i)
    (fun i => (r i).aestronglyMeasurable)
    (fun i => Filter.Eventually.of_forall fun t ht => h i t (uIoc_subset_uIcc ht))
    (Filter.Eventually.of_forall fun _ _ => m) intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht => l t (uIoc_subset_uIcc ht))

theorem Rate.uniform_row (h : Rate c A B d) (σ ν t a : ℝ) (j : Continuous f) :
    ∃ C : ℝ, ∀ s ∈ uIcc a t, ∀ n, ‖K c σ ν n t s * f s‖ ≤ C := by
  let G := fun p : ℝ × ℝ => propagator c σ ν t p.1 p.2 * f p.1
  have p : Continuous G :=
    ((h.regular σ ν).continuous.comp
      (((continuous_const (y := t)).prodMk continuous_fst).prodMk continuous_snd)).mul
      (j.comp continuous_fst)
  obtain ⟨C,v⟩ := (isCompact_uIcc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := uIcc a t ×ˢ Icc 0 (2*π)) p.continuousOn
  refine ⟨C,fun s hs n => ?_⟩
  rw [K,mul_comm _ (f s),← cf_const_mul]
  exact cf_bound (fun x hx => by rw [mul_comm (f s)]; exact v (s,x) ⟨hs,hx⟩) _ _

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.integrate_series
#print axioms MigrationGeometry.Carrier.Evolution.Rate.uniform_row
