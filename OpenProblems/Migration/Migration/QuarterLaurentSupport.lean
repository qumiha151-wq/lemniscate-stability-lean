import Migration.QuarterLaurentResidual

/-! Exact support sizes for the products entering the primitive.
The input bound is the previously checked angle_box. -/

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.Laurent

def Box (J N : ℤ) (p : Series) : Prop :=
  ∀ k ∈ p.support, |k.1| ≤ J ∧ |k.2| ≤ N

namespace Box
variable {J K N M : ℤ} {p q : Series}

theorem zero : Box J N 0 := by simp [Box]

theorem single {j n : ℤ} (a : |j|≤J) (b : |n|≤N) (z : ℂ) :
    Box J N (Finsupp.single (j,n) z) := by
  intro k hk
  have eqn : k=(j,n) := Finset.mem_singleton.mp (Finsupp.support_single_subset hk)
  subst k
  exact ⟨a,b⟩

theorem add (hp : Box J N p) (hq : Box J N q) : Box J N (p+q) := by
  intro k hk
  exact (Finset.mem_union.mp (Finsupp.support_add hk)).elim (hp k) (hq k)

theorem sub (hp : Box J N p) (hq : Box J N q) : Box J N (p-q) := by
  intro k hk
  by_cases a : k ∈ p.support
  · exact hp k a
  by_cases b : k ∈ q.support
  · exact hq k b
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.notMem_support_iff.mp a,
    Finsupp.notMem_support_iff.mp b,sub_zero] at hk
  exact False.elim (hk rfl)

theorem sum {α : Type} (s : Finset α) (f : α → Series)
    (h : ∀ i ∈ s, Box J N (f i)) : Box J N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mono (hp : Box J N p) (a : J≤K) (b : N≤M) : Box K M p :=
  fun k hk => ⟨(hp k hk).1.trans a,(hp k hk).2.trans b⟩

theorem twist_closed (hp : Box J N p) (σ : ℤ → ℂ) : Box J N (twist σ p) := by
  unfold twist Finsupp.sum
  apply sum
  intro k hk
  exact single (hp k hk).1 (hp k hk).2 _

theorem product (hp : Box J N p) (hq : Box K M q) :
    Box (J+K) (N+M) (convolve p q) := by
  unfold convolve Finsupp.sum
  apply sum
  intro k hk
  apply sum
  intro l hl
  exact single ((abs_add_le _ _).trans (add_le_add (hp k hk).1 (hq l hl).1))
    ((abs_add_le _ _).trans (add_le_add (hp k hk).2 (hq l hl).2)) _

theorem card (hp : Box J N p) :
    p.support.card ≤ (2*J+1).toNat * (2*N+1).toNat := by
  have sub : p.support ⊆ (Finset.Icc (-J) J) ×ˢ (Finset.Icc (-N) N) := by
    intro k hk
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp (hp k hk).1),
      Finset.mem_Icc.mpr (abs_le.mp (hp k hk).2)⟩
  apply (Finset.card_le_card sub).trans_eq
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  congr 2 <;> omega

end Box
end MigrationGeometry.RestartDuhamel.Laurent

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel Laurent
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000

private theorem harmonic_box {j : ℕ} (h : j ≤ 10) : Box 10 0 (harmonic j) := by
  have r : |(j:ℤ)| ≤ 10 := by simp; omega
  exact (Box.single r (by simp) _).add (Box.single (by rw [abs_neg]; exact r) (by simp) _)

private theorem spatial_box {a : Raw} (h : a.space ≤ 3697) : Box 0 3697 (spatialPair a) := by
  have r : |(a.space:ℤ)| ≤ 3697 := by simp; omega
  unfold spatialPair
  split
  · exact Box.single (by simp) (by norm_num) _
  · exact (Box.single (by simp) r _).add (Box.single (by simp) (by rw [abs_neg]; exact r) _)

private theorem list_box (l : List Raw) (h : ∀ a ∈ l, a.time≤10 ∧ a.space≤3697) :
    Box 10 3697 (l.map fun a => convolve (harmonic a.time) (spatialPair a)).sum := by
  induction l with
  | nil => exact Box.zero
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp h
    exact ((harmonic_box ha.1).product (spatial_box ha.2)).add (ih hl)

theorem archive_box : Box 10 3697 archiveSeries := by
  apply Box.twist_closed
  apply list_box
  simpa only [List.all_eq_true,decide_eq_true_eq] using angle_box

theorem stress_box : Box 40 14788 stressSeries := by
  have v : Box 10 3697 slopeSeries := archive_box.twist_closed _
  have w : Box 10 3697 secondSeries := v.twist_closed _
  have sq : Box 20 7394 squareSeries := v.product v
  exact ((w.product w).mono (by norm_num) (by norm_num)).sub
    ((sq.product sq).twist_closed _)

theorem primitive_size :
    (primitive stressSeries).support.card ≤ 81 * 29577 := by
  have h : Box 40 14788 (primitive stressSeries) := stress_box.twist_closed _
  exact h.card

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.primitive_size
