import Migration.ClockworkFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


/-- Integrate on successive cells of a uniform mesh covering the whole line. -/
theorem grid_integral {f : ℝ → ℝ} (hf : Integrable f) {h : ℝ} (hh : 0 < h) :
    HasSum (fun n : ℤ => ∫ x in h*(n:ℝ)..h*((n:ℝ)+1), f x) (∫ x, f x) := by
  let A := fun n : ℤ => Ioc (h*(n:ℝ)) (h*((n:ℝ)+1))
  have union : (⋃ n, A n) = univ := by
    apply eq_univ_of_forall
    intro x
    refine mem_iUnion.mpr ⟨⌈x/h⌉-1,?_⟩
    unfold A
    rw [mem_Ioc, mul_comm h, mul_comm h, ← lt_div_iff₀ hh, ← div_le_iff₀ hh]
    push_cast
    rw [sub_add_cancel]
    exact ⟨by linarith only [Int.ceil_lt_add_one (x/h)],
      Int.le_ceil _⟩
  have apart {i j : ℤ} (l : i < j) : Disjoint (A i) (A j) := by
    have e : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show i+1 ≤ j by omega)
    exact Set.disjoint_left.mpr (fun _ hi hj =>
      not_lt_of_ge (hi.2.trans (mul_le_mul_of_nonneg_left e hh.le)) hj.1)
  have dis : Pairwise (fun i j => Disjoint (A i) (A j)) :=
    fun _ _ ne => ne.lt_or_gt.elim apart (fun l => (apart l).symm)
  have s := hasSum_integral_iUnion (s:=A) (f:=f) (fun _ => measurableSet_Ioc) dis hf.integrableOn
  rw [union,setIntegral_univ] at s
  exact s.congr_fun (fun n => (intervalIntegral.integral_of_le
    (mul_le_mul_of_nonneg_left (by linarith : (n:ℝ) ≤ (n:ℝ)+1) hh.le)))

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.grid_integral
