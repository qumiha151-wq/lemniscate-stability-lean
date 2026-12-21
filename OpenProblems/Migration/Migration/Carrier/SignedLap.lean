import Migration.Carrier.TurnHomotopy

/-! # A signed traversal multiplies the tangent increment by its signed multiplicity -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Degree
open Gap Repeat
variable {F : ℝ → ℝ → ℂ} {X Y : ℝ → ℂ} {c x s t T : ℝ} {m n : ℤ}

def lap {E : Type*} (c : ℝ) (f : ℝ → E) (x : ℝ) := f (c*x)

theorem periodic_lap {E : Type*} {f : ℝ → E} (d : Function.Periodic f (2*π)) (m : ℤ) :
    Function.Periodic (lap m f) (2*π) := by
  intro x
  rw [lap,lap,mul_add,d.int_mul m]

theorem deriv_lap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) (f : ℝ → E)
    (x : ℝ) : deriv (lap c f) x = c • deriv f (c*x) := deriv_comp_mul_left c f x

theorem increment {f : ℝ → ℝ} {b : ℝ} (e : ∀ x, f (x+2*π) = f x + b) (x : ℝ) (m : ℤ) :
    f (x+(m:ℝ)*(2*π)) = f x + (m:ℝ)*b := by
  have p : Function.Periodic (fun t => f t - b*t/(2*π)) (2*π) := by
    intro t
    dsimp only
    rw [e]
    field_simp [period_pos.ne']
    ring
  have u := p.int_mul m x
  field_simp [period_pos.ne'] at u
  rw [← mul_assoc (m:ℝ)]
  apply mul_right_cancel₀ period_pos.ne'
  linarith

theorem Turns.lap (j : Turns X n) (r : m ≠ 0) : Turns (Degree.lap m X) (m*n) := by
  obtain ⟨u,φ,c,v,e⟩ := j
  have y : (m:ℝ) ≠ 0 := by exact_mod_cast r
  have k (x : ℝ) : deriv (Degree.lap m X) x ≠ 0 := by
    rw [deriv_lap]; exact smul_ne_zero y (u _)
  have l : Continuous (Degree.lap m φ) := c.comp (continuous_const.mul continuous_id)
  have d (x : ℝ) : Degree.lap m φ (x+2*π) =
      Degree.lap m φ x + ((m*n:ℤ):ℝ)*(2*π) := by
    rw [Degree.lap,Degree.lap,mul_add,increment e,Int.cast_mul,mul_assoc]
  rcases y.lt_or_gt with w|w
  · refine ⟨k,fun x => Degree.lap m φ x + π,l.add continuous_const,?_,fun x => ?_⟩
    · intro x
      rw [Angle.coe_add,Degree.lap,v,deriv_lap,Complex.real_smul,
        show ((m:ℝ):ℂ)*deriv X (m*x) = ((-(m:ℝ):ℝ):ℂ) * (-deriv X (m*x)) by simp,
        Complex.arg_real_mul _ (neg_pos.mpr w),Complex.arg_neg_coe_angle (u _)]
    dsimp only
    rw [d,add_right_comm]
  refine ⟨k,_,l,fun x => ?_,d⟩
  rw [Degree.lap,v,deriv_lap,Complex.real_smul,Complex.arg_real_mul _ w]

end Degree

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Degree.increment
#print axioms MigrationGeometry.Carrier.Degree.Turns.lap
