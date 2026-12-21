import Migration.Carrier.PeriodEmbedding

/-! # Macroscopic position control bounds all chords longer than a fixed distance -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Chord
variable {E : Type} [TopologicalSpace E] {Y Z : E → ℝ → ℂ} {D : ℝ}
  {s t r h : ℝ} {i : E}
variable {X : ℝ → ℂ} {n C ε m : ℝ}

structure Fit (Y Z X : ℝ → ℂ) (n C ε : ℝ) : Prop where
  pos : 0 < n
  per : Function.Periodic X (2*(n*π))
  diff : Differentiable ℝ X
  position : ∀ s, ‖X s - ((n*drift : ℝ):ℂ) * Y (s/n)‖ ≤ C
  slope : ∀ s, ‖deriv X s - Z (s/n)*T s‖ ≤ ε

theorem perturbed {x y a b : ℂ} (u : ‖x-a‖ ≤ C) (v : ‖y-b‖ ≤ C) :
    ‖a-b‖ - 2*C ≤ ‖x-y‖ := by
  have e := norm_sub_le (y-b) (x-a)
  have l := norm_sub_norm_le (a-b) (x-y)
  rw [show a-b-(x-y) = (y-b)-(x-a) by abel] at l
  linarith

omit [TopologicalSpace E] in
theorem long (u : Fit (Y i) (Z i) X n C ε) (p : 0 < m)
    (b : ∀ s, ∀ h ∈ Icc 0 π, m*h ≤ ‖Y i (s+h) - Y i s‖)
    (r : h ∈ Icc 0 (n*π)) (d : (4*C+1)/(drift*m) ≤ h) (s : ℝ) :
    (drift*m/2)*h ≤ ‖X (s+h)-X s‖ := by
  have a := u.pos
  have g := drift_pos
  have j := b (s/n) (h/n) ⟨div_nonneg r.1 a.le,(div_le_iff₀ a).mpr (by linarith [r.2])⟩
  rw [← add_div] at j
  have z := mul_le_mul_of_nonneg_left j (mul_pos a g).le
  have y := (div_le_iff₀ (mul_pos g p)).mp d
  rw [show n*drift*(m*(h/n)) = drift*m*h by field_simp] at z
  apply le_trans _ (perturbed (u.position (s+h)) (u.position s))
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos a g)]
  linarith

end Chord

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Chord.long
