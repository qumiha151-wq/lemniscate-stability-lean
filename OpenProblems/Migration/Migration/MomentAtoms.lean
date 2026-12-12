import Migration.MomentRawFacts
import Migration.QuarterMomentsActual

/-! Real spatial waves split into two Laurent monomials. The positive
cosine clock splits into two time rows, with the same total mass. -/

noncomputable section
open scoped ComplexConjugate
namespace MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
open MigrationGeometry.RestartDuhamel Laurent

set_option maxHeartbeats 1000000

def pair (j : ℤ) (n : ℕ) (z : ℂ) : Series :=
  Finsupp.single (j,(n:ℤ)) z + Finsupp.single (j,-(n:ℤ)) (conj z)

def cell (a : Raw) (z : ℂ) : Series :=
  if a.time=0 then pair 0 a.space z
  else pair a.time a.space (z/2) + pair (-(a.time:ℤ)) a.space (z/2)

def row (f : Raw → ℂ) (l : List Raw) : Series := (l.map fun a => cell a (f a)).sum

theorem row_append (f : Raw → ℂ) (l r : List Raw) :
    row f (l++r) = row f l + row f r := by simp [row]

theorem row_cons (f : Raw → ℂ) (a : Raw) (l : List Raw) :
    row f (a::l) = cell a (f a)+row f l := rfl

theorem pair_support {j : ℤ} {n : ℕ} {z : ℂ} {k : ℤ×ℤ}
    (hk : k ∈ (pair j n z).support) : k.1 = j ∧ k.2.natAbs = n := by
  rcases Finset.mem_union.mp (Finsupp.support_add hk) with h|h
  · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
    simp
  · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
    simp

theorem cell_support {a : Raw} {z : ℂ} {k : ℤ×ℤ} (hk : k ∈ (cell a z).support) :
    k.2.natAbs = a.space := by
  unfold cell at hk
  split at hk
  · exact (pair_support hk).2
  · rcases Finset.mem_union.mp (Finsupp.support_add hk) with h|h <;> exact (pair_support h).2

theorem row_support {f : Raw → ℂ} {l : List Raw} {k : ℤ×ℤ} (hk : k ∈ (row f l).support) :
    ∃ a∈l, k.2.natAbs = a.space := by
  induction l with
  | nil => simp [row] at hk
  | cons a l ih =>
    rw [row_cons] at hk
    rcases Finset.mem_union.mp (Finsupp.support_add hk) with h|h
    · exact ⟨a,List.mem_cons_self,cell_support h⟩
    · obtain ⟨b,hb,e⟩ := ih h
      exact ⟨b,List.mem_cons_of_mem _ hb,e⟩

theorem peak_off {p : Series} {n : ℤ} (off : ∀ k∈p.support, k.2≠n) :
    peak p n=0 := by
  unfold peak Finsupp.sum
  exact Finset.sum_eq_zero fun k h => if_neg (off k h).symm

theorem pair_disjoint (j : ℤ) {n : ℕ} (hn : n≠0) (z : ℂ) :
    Disjoint (Finsupp.single (j,(n:ℤ)) z).support
      (Finsupp.single (j,-(n:ℤ)) (conj z)).support := by
  apply Finset.disjoint_left.mpr
  intro k hx hy
  have x := Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
  have y := Finset.mem_singleton.mp (Finsupp.support_single_subset hy)
  have e := congrArg Prod.snd (x.symm.trans y)
  dsimp only at e
  omega

theorem pair_mass (j : ℤ) (n : ℕ) (z : ℂ) : mass (pair j n z) ≤ 2*‖z‖ := by
  apply (mass_add ..).trans
  rw [mass_single,mass_single,Complex.norm_conj,two_mul]

theorem pair_peak (j : ℤ) {n : ℕ} (hn : n≠0) (z : ℂ) (m : ℤ) :
    peak (pair j n z) m ≤ ‖z‖ := by
  unfold peak pair
  rw [Finsupp.sum_add_index_of_disjoint (pair_disjoint j hn z),
    Finsupp.sum_single_index (by simp),Finsupp.sum_single_index (by simp)]
  simp only [Complex.norm_conj]
  split_ifs <;> first | omega | simp

theorem pair_energy (j : ℤ) {n : ℕ} (hn : n≠0) (z : ℂ) :
    squareMass (pair j n z) = 2*‖z‖^2 := by
  unfold squareMass pair
  rw [Finsupp.sum_add_index_of_disjoint (pair_disjoint j hn z),
    Finsupp.sum_single_index (by simp),Finsupp.sum_single_index (by simp),Complex.norm_conj,two_mul]

theorem cell_mass (a : Raw) (z : ℂ) : mass (cell a z) ≤ 2*‖z‖ := by
  unfold cell
  split
  · exact pair_mass ..
  · apply ((mass_add ..).trans (add_le_add (pair_mass ..) (pair_mass ..))).trans
    rw [norm_div]
    norm_num
    exact le_of_eq (by ring)

theorem cell_peak (a : Raw) {z : ℂ} (zero : a.space=0 → z=0) (m : ℤ) :
    peak (cell a z) m ≤ ‖z‖ := by
  by_cases e : a.space=0
  · simp [zero e,cell,pair,peak]
  unfold cell
  split
  · exact pair_peak _ e _ _
  · rename_i t
    have hd : Disjoint (pair a.time a.space (z/2)).support
        (pair (-(a.time:ℤ)) a.space (z/2)).support := by
      apply Finset.disjoint_left.mpr
      intro k h₁ h₂
      have b₁ := (pair_support h₁).1
      have b₂ := (pair_support h₂).1
      omega
    unfold peak
    rw [Finsupp.sum_add_index_of_disjoint hd]
    apply (add_le_add (pair_peak _ e _ m) (pair_peak _ e _ m)).trans
    rw [norm_div]
    norm_num

theorem row_disjoint {a : Raw} {l : List Raw}
    (h : ∀ b∈l, a.space < b.space) (z : ℂ) (f : Raw → ℂ) :
    Disjoint (cell a z).support (row f l).support := by
  apply Finset.disjoint_left.mpr
  intro k ha hb
  obtain ⟨b,bm,be⟩ := row_support hb
  exact (h b bm).ne ((cell_support ha).symm.trans be)

end MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments.cell_peak
