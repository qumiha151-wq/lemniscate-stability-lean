import Migration.Carrier.StableEmbedding

/-! # Cancellation of oscillations on the mesh of whole periods -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Repeat
variable {w f g : ℝ → ℝ} {n i : ℕ} {m B ε a b : ℝ}

def size (n : ℕ) := 2*π/(n:ℝ)
def point (n i : ℕ) := (i:ℝ) * size n

theorem size_pos (p : 0 < n) : 0 < size n := div_pos period_pos (by exact_mod_cast p)
@[simp] theorem start (n : ℕ) : point n 0 = 0 := by simp [point]

theorem finish (p : 0 < n) : point n n = 2*π := by
  rw [point,size,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

theorem mesh (p : 0 < n) (j : i < n) :
    0 ≤ point n i ∧ point n (i+1) ≤ 2*π ∧ point n (i+1) = point n i + size n := by
  have k := (size_pos p).le
  refine ⟨mul_nonneg (Nat.cast_nonneg _) k,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j) k).trans_eq (finish p)
  simp [point,add_mul]

theorem cancel (p : 0 < n) (q : Function.Periodic w (2*π))
    (z : prim w (2*π) = 0) (a : ℝ) :
    (∫ x in a..a+size n, w ((n:ℝ)*x)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left w (by positivity : (n:ℝ) ≠ 0),
    mul_add,show (n:ℝ)*size n = 2*π from finish p,
    q.intervalIntegral_add_eq _ 0,zero_add]
  unfold prim at z
  rw [z,smul_zero]

theorem part_bound (p : 0 < n) (q : Function.Periodic w (2*π))
    (z : prim w (2*π) = 0) (c : Continuous w) (d : Continuous f)
    (r : ∀ s, |w s| ≤ B) (a : ℝ)
    (u : ∀ s ∈ Icc a (a+size n), |f s - f a| ≤ ε) :
    |∫ x in a..a+size n, w ((n:ℝ)*x) * f x| ≤ B*ε*size n := by
  let v (s : ℝ) := w ((n:ℝ)*s)
  have k : Continuous v := c.comp (continuous_const.mul continuous_id)
  have e : (∫ x in a..a+size n, v x * (f x - f a)) =
      ∫ x in a..a+size n, v x * f x := by
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (f := fun s => v s*f s) (g := fun s => v s*f a)
      ((k.mul d).intervalIntegrable _ _) ((k.mul continuous_const).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const,show (∫ s in a..a+size n, v s) = 0 from cancel p q z a,
      zero_mul,sub_zero]
  change |∫ x in a..a+size n, v x*f x| ≤ _
  rw [← e,← Real.norm_eq_abs]
  have l := size_pos p
  have s : |a + size n - a| = size n := by rw [add_sub_cancel_left,abs_of_pos l]
  apply le_trans _ (congrArg (fun x => B*ε*x) s).le
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x y
  rw [uIoc_of_le (le_add_of_nonneg_right l.le)] at y
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (r _) (u x (Ioc_subset_Icc_self y)) (abs_nonneg _) ((abs_nonneg _).trans (r 0))

end Repeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Repeat.cancel
#print axioms MigrationGeometry.Carrier.Repeat.part_bound
