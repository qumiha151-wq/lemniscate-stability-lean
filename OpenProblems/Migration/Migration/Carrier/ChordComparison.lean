import Migration.Carrier.ChordFamily

/-! # Compare chords by integrating a bound on the derivative error -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Chord
variable {E : Type} [TopologicalSpace E] {Y Z : E → ℝ → ℂ} {D : ℝ}
  {s t r h : ℝ} {i : E}

theorem estimate {f g u v : ℝ → ℂ} {b : ℝ} (p : 0 ≤ h)
    (df : ∀ s, HasDerivAt f (u s) s) (dg : ∀ s, HasDerivAt g (v s) s)
    (e : ∀ x ∈ Icc s (s+h), ‖u x - v x‖ ≤ b) :
    ‖g (s+h) - g s‖ - b*h ≤ ‖f (s+h) - f s‖ := by
  have d := norm_image_sub_le_of_norm_deriv_le_segment' (f := f-g) (f' := u-v)
    (fun x _ => ((df x).sub (dg x)).hasDerivWithinAt)
    (fun x w => e x (Ico_subset_Icc_self w)) (s+h)
    (right_mem_Icc.mpr (le_add_of_nonneg_right p))
  rw [add_sub_cancel_left,Pi.sub_apply,Pi.sub_apply,
    show f (s+h)-g (s+h)-(f s-g s) = (f (s+h)-f s)-(g (s+h)-g s) by abel,
    norm_sub_rev] at d
  linarith [norm_sub_norm_le (g (s+h)-g s) (f (s+h)-f s)]

theorem near {f u : ℝ → ℂ} {b : ℝ} (p : 0 ≤ h)
    (df : ∀ s, HasDerivAt f (u s) s) (e : ∀ x ∈ Icc s (s+h), ‖u x - u s‖ ≤ b) :
    (‖u s‖-b)*h ≤ ‖f (s+h) - f s‖ := by
  have dg (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)*u s) (u s) x := by
    apply ((hasDerivAt_id' x).ofReal_comp.mul_const (u s)).congr_deriv
    simp
  have a := estimate p df dg e
  rw [Complex.ofReal_add,add_mul,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg p] at a
  linarith

variable [CompactSpace E] [Nonempty E]

theorem Family.small (u : Family Y Z D) :
    ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧ ∀ i s, ∀ h ∈ Icc 0 δ,
      b*h ≤ ‖Y i (s+h) - Y i s‖ := by
  obtain ⟨z,p,v⟩ := u.minimum_speed
  obtain ⟨δ,d,a⟩ := u.modulus (half_pos p)
  refine ⟨z/2,δ,half_pos p,d,fun i s h j => ?_⟩
  apply (mul_le_mul_of_nonneg_right (by linarith [v i s] : z/2 ≤ ‖Z i s‖-z/2) j.1).trans
  apply near j.1 (u.dy i)
  intro x k
  have t := a i s (x-s) ⟨by linarith [k.1],by linarith [k.2,j.2]⟩
  rw [add_sub_cancel] at t
  exact t.le

end Chord

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Chord.estimate
#print axioms MigrationGeometry.Carrier.Chord.Family.small
