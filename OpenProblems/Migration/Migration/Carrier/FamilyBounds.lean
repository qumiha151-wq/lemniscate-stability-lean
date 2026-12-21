import Migration.Carrier.IntegralBounds

/-! # Uniform estimates stable under fixed coefficients and integration -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {ι : Type} {R : ι → ℝ} {F G : ι → ℝ → ℝ} {g : ℝ → ℝ} {L : ℝ}

structure Bound {ι : Type} (L : ℝ) (R : ι → ℝ) (F : ι → ℝ → ℝ) : Prop where
  cont : ∀ i, Continuous (F i)
  estimate : ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ s ∈ Icc 0 L, |F i s| ≤ C * R i

theorem coefficient (cg : Continuous g) (L : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ s ∈ Icc 0 L, |g s| ≤ K := by
  obtain ⟨K,h⟩ := (isCompact_Icc (a := 0) (b := L)).exists_bound_of_continuousOn cg.continuousOn
  exact ⟨|K|+1,by positivity,fun s u => by
    rw [← Real.norm_eq_abs]; exact (h s u).trans (by linarith [le_abs_self K])⟩

namespace Bound

theorem add (a : Bound L R F) (b : Bound L R G) :
    Bound L R (fun i s => F i s + G i s) := by
  obtain ⟨C,p,h⟩ := a.estimate
  obtain ⟨D,q,k⟩ := b.estimate
  refine ⟨fun i => (a.cont i).add (b.cont i),C+D,add_pos p q,fun i s u => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h i s u) (k i s u))

theorem sub (a : Bound L R F) (b : Bound L R G) :
    Bound L R (fun i s => F i s - G i s) := by
  obtain ⟨C,p,h⟩ := a.estimate
  obtain ⟨D,q,k⟩ := b.estimate
  refine ⟨fun i => (a.cont i).sub (b.cont i),C+D,add_pos p q,fun i s u => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (h i s u) (k i s u))

theorem mul (a : Bound L R F) (c : Continuous g) :
    Bound L R (fun i s => g s * F i s) := by
  obtain ⟨C,p,h⟩ := a.estimate
  obtain ⟨D,q,k⟩ := coefficient c L
  refine ⟨fun i => c.mul (a.cont i),D*C,mul_pos q p,fun i s u => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul (k s u) (h i s u) (abs_nonneg _) q.le

theorem last (a : Bound L R F) (l : 0 ≤ L) : Bound L R (fun i _ => F i L) := by
  obtain ⟨C,p,h⟩ := a.estimate
  exact ⟨fun _ => continuous_const,C,p,fun i _ _ => h i L ⟨l,le_rfl⟩⟩

theorem integrate (a : Bound L R F) (l : 0 < L) : Bound L R (fun i => prim (F i)) := by
  obtain ⟨C,p,h⟩ := a.estimate
  refine ⟨fun i => prim_cont (a.cont i),L*C,mul_pos l p,fun i s u => ?_⟩
  rw [mul_assoc]
  exact (prim_le (a.cont i) u).trans (area_le_const (a.cont i) l.le (h i))

theorem weight (c : ∀ i, Continuous (F i)) (l : 0 < L) (b : ∀ i, area L (F i) ≤ R i)
    (h : Continuous g) : Bound L R (fun i => prim (fun s => g s * F i s)) := by
  obtain ⟨D,q,k⟩ := coefficient h L
  refine ⟨fun i => prim_cont (h.mul (c i)),D,q,fun i s u => ?_⟩
  exact (prim_le (h.mul (c i)) u).trans ((area_mul h (c i) l.le k).trans
    (mul_le_mul_of_nonneg_left (b i) q.le))

end Bound

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Bound.integrate
#print axioms MigrationGeometry.Carrier.Bound.weight
