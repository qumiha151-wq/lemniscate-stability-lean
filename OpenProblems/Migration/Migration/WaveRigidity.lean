import Migration.WaveReach

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Sheet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I : Set ℝ} {p : Sheet I E} {e : ℝ → ℝ → ℝ} {a b C P : ℝ}

theorem ceiling (hi : Icc a b ⊆ I) (g : p.Regular e)
    (hp : 0 < P) (per : ∀ r ∈ Icc a b, Function.Periodic (p.R r) P)
    (bd : ∀ x, p.R a x ≤ C) (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) : p.R t x ≤ C := by
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have inc : Icc a t ⊆ I := sub.trans hi
  apply circle (f := p.R) (j := p.flux) (d := p.D) (h := p.source)
    (c := fun r z => (p.source r z + p.loss r z) / p.D r z) ht.1 hp
    (g.joint.mono (fun _ h => ⟨inc h.1,mem_univ _⟩)) (fun r h => per r (sub h))
    (fun _ h => p.time (inc h)) (fun _ h => p.positive (inc h))
    (fun _ h => p.space (inc h)) (fun _ h => p.flux_law (inc h)) _ bd
  intro r hr z he
  by_contra! l
  exact (div_pos (add_pos_of_pos_of_nonneg l (sq_nonneg _)) (p.positive (inc hr) z)).not_ge he

theorem constant_level (h : a < b) (hi : Icc a b ⊆ I) (g : p.Regular e)
    (bd : ∀ t ∈ Icc a b, ∀ x, p.R t x ≤ C) {y : ℝ} (hit : C ≤ p.R b y)
    (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) : p.R t x = C := by
  apply (bd t ht x).antisymm
  have pre (r : ℝ) (hr : r ∈ Ico a b) : C ≤ p.R r x := by
    have sub : Icc r b ⊆ Icc a b := Icc_subset_Icc_left hr.1
    by_contra! lo
    exact (strict (y := y) hr.2 (sub.trans hi) g (fun u hu => bd u (sub hu)) lo).not_ge hit
  have c : ContinuousOn (fun r => p.R r x) (Icc a b) :=
    fun r hr => (p.time (hi hr) x).continuousAt.continuousWithinAt
  have cs := c.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := C))
  have sub : closure (Ico a b) ⊆ {r ∈ Icc a b | C ≤ p.R r x} :=
    closure_minimal (fun r hr => ⟨⟨hr.1,hr.2.le⟩,pre r hr⟩) cs
  rw [closure_Ico h.ne] at sub
  exact (sub ht).2

theorem frozen (h : a < b) (hi : Icc a b ⊆ I)
    (flat : ∀ t ∈ Icc a b, ∀ x, p.R t x = C)
    {t : ℝ} (ht : t ∈ Icc a b) (x : ℝ) : p.V t x = 0 := by
  have d := (p.dissipation (hi ht) x).hasDerivWithinAt (s := Icc a b)
  have c : p.R t = fun _ => C := funext (flat t ht)
  have d0 : HasDerivWithinAt (fun r => p.R r x) 0 (Icc a b) t :=
    (hasDerivWithinAt_const t (Icc a b) C).congr (fun r hr => flat r hr x) (flat t ht x)
  have w := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc h t ht) d d0
  rw [c] at w
  simpa using w

theorem static (h : a < b) (hi : Icc a b ⊆ I) (g : p.Regular e)
    (hp : 0 < P) (per : ∀ r ∈ Icc a b, Function.Periodic (p.R r) P)
    (bd : ∀ x, p.R a x ≤ C) {y : ℝ} (hit : C ≤ p.R b y) :
    ∀ t ∈ Icc a b, p.X t = p.X a ∧ ∀ z, p.V t z = 0 := by
  have f := constant_level h hi g (ceiling hi g hp per bd) hit
  have v (s : ℝ) (hs : s ∈ Icc a b) (x : ℝ) := frozen h hi f hs x
  intro t ht
  refine ⟨funext fun x => ?_,v t ht⟩
  apply constant_of_has_deriv_right_zero (f := fun s => p.X s x) (b := b) _ _ t ht
  · exact fun s hs => (p.dt s (hi hs) x).continuousAt.continuousWithinAt
  · intro s hs
    have l : s ∈ Icc a b := ⟨hs.1,hs.2.le⟩
    rw [← v s l x]
    exact (p.dt s (hi l) x).hasDerivWithinAt

end Sheet

end MigrationGeometry.Wave
#print axioms MigrationGeometry.Wave.Sheet.static
