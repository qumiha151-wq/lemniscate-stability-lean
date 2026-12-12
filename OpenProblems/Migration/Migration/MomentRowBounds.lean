import Migration.MomentAtoms

/-! Additive and per-frequency bounds from ordered scans. Distinct
spatial frequencies are disjoint even across the reflected modes. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
open MigrationGeometry.RestartDuhamel Laurent

theorem sum_cost (f : Raw → ℂ) (c : Count → ℕ) (B : ℝ)
    (hzero : c nilCount=0) (hadd : ∀ x y, c (x.join y)=c x+c y)
    (bound : ∀ a, 2*‖f a‖ ≤ (c (countOne a):ℝ)/B)
    (l : List Raw) : mass (row f l) ≤ (c (count l):ℝ)/B := by
  induction l with
  | nil => simp [count,hzero,row,mass]
  | cons a l ih =>
    rw [row_cons,count,hadd,Nat.cast_add,add_div]
    exact (mass_add ..).trans (add_le_add ((cell_mass ..).trans (bound a)) ih)

theorem peak_add (p q : Series) (n : ℤ) :
    peak (p+q) n ≤ peak p n + peak q n := by
  unfold peak
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_add _ (by simp),
    Finsupp.sum_of_support_subset p (Finset.subset_union_left (s₂:=q.support)) _ (by simp),
    Finsupp.sum_of_support_subset q (Finset.subset_union_right (s₁:=p.support)) _ (by simp),
    ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  by_cases e : n=k.2
  · simpa only [e,if_true,Finsupp.add_apply] using norm_add_le (p k) (q k)
  · simp [e]

theorem row_peak (f : Raw → ℂ) (c : Count → ℕ) (B : ℝ) (b : 0 < B)
    (hmax : ∀ x y, c (x.join y)=max (c x) (c y))
    (nz : ∀ a : Raw, a.space=0 → f a=0)
    (bound : ∀ a, ‖f a‖ ≤ (c (countOne a):ℝ)/B)
    (n : ℤ) {l : List Raw} (ord : List.Pairwise (fun a b : Raw => a.space<b.space) l) :
    peak (row f l) n ≤ (c (count l):ℝ)/B := by
  induction l with
  | nil =>
    rw [show row f []=0 from rfl]
    simpa only [peak,Finsupp.sum_zero_index] using
      (div_nonneg (Nat.cast_nonneg (α:=ℝ) (c (count []))) b.le)
  | cons a l ih =>
    obtain ⟨tail,ord⟩ := List.pairwise_cons.mp ord
    rw [row_cons,count,hmax,Nat.cast_max]
    apply (peak_add ..).trans
    by_cases e : n.natAbs=a.space
    · have off : peak (row f l) n = 0 := by
        apply peak_off
        intro k hk eqn
        obtain ⟨u,hu,p⟩ := row_support hk
        rw [eqn,e] at p
        exact (tail u hu).ne p
      rw [off,add_zero]
      exact ((cell_peak _ (nz a) _).trans (bound a)).trans
        (div_le_div_of_nonneg_right (le_max_left ..) b.le)
    · have off : peak (cell a (f a)) n = 0 := by
        apply peak_off
        intro k hk eqn
        exact e (eqn ▸ cell_support hk)
      rw [off,zero_add]
      exact (ih ord).trans (div_le_div_of_nonneg_right (le_max_right ..) b.le)

theorem sum_energy (f : Raw → ℂ) (c : Count → ℕ) (B : ℝ)
    (hzero : c nilCount=0) (hadd : ∀x y, c (x.join y)=c x+c y)
    (bound : ∀ a, squareMass (cell a (f a)) ≤ (c (countOne a):ℝ)/B)
    {l : List Raw} (ord : List.Pairwise (fun a b : Raw => a.space<b.space) l) :
    squareMass (row f l) ≤ (c (count l):ℝ)/B := by
  induction l with
  | nil => simp [count,hzero,row,squareMass]
  | cons a l ih =>
    obtain ⟨tail,ord⟩ := List.pairwise_cons.mp ord
    rw [row_cons,count,hadd,Nat.cast_add,add_div]
    unfold squareMass
    rw [Finsupp.sum_add_index_of_disjoint (row_disjoint tail _ _)]
    exact add_le_add (bound a) (ih ord)

end MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments.row_peak
