import Migration.MomentWordEvaluation
import Migration.MomentStaticRows

/-! Exact identification and bounds for the clipped archive square. -/

noncomputable section
open scoped ComplexConjugate
namespace MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
open MigrationGeometry.RestartDuhamel Laurent Launch.Slab000 CrossRaw
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxHeartbeats 1200000

theorem clock_zero : ∀ a ∈ angleT0, a.time=0 := by
  intro a ha
  have h := List.all_eq_true.mp angleT0_checked a ha
  exact (of_decide_eq_true h).1

theorem square_times : ∀ a∈staticSquare, a.time=0 := fun a ha =>
  beq_iff_eq.mp (List.all_eq_true.mp static_time a ha)

private theorem row_static {l : List Raw} (ht : ∀ a∈l, a.time=0) (f : Raw → ℂ) :
    Static (row f l) := by
  induction l with
  | nil => simp [Static,row]
  | cons a l ih =>
    obtain ⟨ta,tl⟩ := List.forall_mem_cons.mp ht
    intro k hk
    rw [row_cons,cell,if_pos ta] at hk
    rcases Finset.mem_union.mp (Finsupp.support_add hk) with p|p
    · exact (pair_support p).1
    · exact ih tl _ p

theorem square_eq : shortSquare = squareRows := by
  apply static_eq (clipped_static slopeSeries) (row_static square_times squareAmp)
  intro x
  change value shortSquare _ _ = _
  rw [shortSquare,selected_eq]
  exact product_word static_product clock_zero
    (fun a h => ((ordered_ok static_order).inside a h).2) square_times x

private theorem square_mass (l : List Raw) :
    mass (row squareAmp l) ≤ (squareCost l:ℝ)/(2*4096^2) := by
  induction l with
  | nil => simp [mass,row,squareCost]
  | cons a l ih =>
    have e : squareCost (a::l)=cost2 a.re a.im+squareCost l := rfl
    rw [row_cons,e,Nat.cast_add,add_div]
    apply (mass_add ..).trans
    refine add_le_add ((cell_mass ..).trans ?_) ih
    rw [squareAmp,laneValue,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),←mul_div_assoc]
    exact div_le_div_of_nonneg_right (gauss_bound ..) (by positivity)

private theorem pair_energy_le (n : ℕ) (z : ℂ) :
    squareMass (pair 0 n z) ≤ (if n=0 then (4:ℝ) else 2)*‖z‖^2 := by
  by_cases h : n=0
  · subst n
    rw [pair,Nat.cast_zero,neg_zero,←Finsupp.single_add,squareMass,
      Finsupp.sum_single_index (by simp),if_pos rfl]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans_eq
    rw [Complex.norm_conj]
    ring
  rw [if_neg h,pair_energy _ h]

private theorem square_energy (l : List Raw) (ht : ∀ a∈l, a.time=0)
    (ord : List.Pairwise (fun a b : Raw => a.space<b.space) l) :
    squareMass (row squareAmp l) ≤ (squareTotal l:ℝ)/(2*4096^2)^2 := by
  induction l with
  | nil => simp [squareMass,row,squareTotal]
  | cons a l ih =>
    obtain ⟨ta,tl⟩ := List.forall_mem_cons.mp ht
    obtain ⟨step,tail⟩ := List.pairwise_cons.mp ord
    have e : squareTotal (a::l)=squarePower a+squareTotal l := rfl
    rw [row_cons,e,Nat.cast_add,add_div,squareMass,
      Finsupp.sum_add_index_of_disjoint (row_disjoint step _ _)]
    apply add_le_add _ (ih tl tail)
    change squareMass (cell a (squareAmp a)) ≤ _
    rw [cell,if_pos ta]
    apply (pair_energy_le ..).trans_eq
    rw [squareAmp,laneValue,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),div_pow,gauss_norm,←mul_div_assoc]
    by_cases z : a.space=0 <;> simp [squareLane,squarePower,z]

theorem actual_square_mass : mass shortSquare ≤ 268000 := by
  rw [square_eq]
  apply (square_mass staticSquare).trans
  rw [static_cost]
  norm_num

theorem actual_square_energy : squareMass shortSquare ≤ 83000000 := by
  rw [square_eq]
  apply (square_energy staticSquare square_times (ordered_ok static_order).sorted).trans
  rw [static_power]
  norm_num

end MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments.actual_square_mass
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments.actual_square_energy
