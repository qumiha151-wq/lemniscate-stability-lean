import Migration.Carrier.ImageError
import Migration.Carrier.StableEmbedding

/-! # Geometric consequences of a positive lower chord ratio on half a period -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y U V : ℝ → ℂ} {a b c r B : ℝ}

structure Embedded (X : ℝ → ℂ) : Prop where
  per : Function.Periodic X (2*π)
  reg : ContDiff ℝ 1 X
  chord : ∃ m : ℝ, 0 < m ∧ Chord.Separation X 1 m

theorem Embedded.simple (h : Embedded X) (s : ℝ) : InjOn X (Ico s (s+2*π)) := by
  obtain ⟨m,p,q⟩ := h.chord
  simpa only [one_mul] using q.simple p (by simpa only [one_mul] using h.per) s

theorem Embedded.regular (h : Embedded X) (x : ℝ) : deriv X x ≠ 0 := by
  obtain ⟨m,p,q⟩ := h.chord
  exact norm_pos_iff.mp (p.trans_le (q.speed one_pos (h.reg.differentiable (by decide)) x))

theorem Embedded.length_pos (h : Embedded X) : 0 < length X := by
  obtain ⟨m,p,q⟩ := h.chord
  have t := (h.reg.continuous_deriv le_rfl).norm
  have j := intervalIntegral.integral_mono_on period_pos.le
    ((continuous_const (y := m)).intervalIntegrable (μ := volume) 0 (2*π))
    (t.intervalIntegrable 0 (2*π))
    (fun s _ => q.speed one_pos (h.reg.differentiable (by decide)) s)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at j
  exact (mul_pos period_pos p).trans_le j

theorem Embedded.perturb (h : Embedded X) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ W : ℝ → ℂ, Function.Periodic W (2*π) → ContDiff ℝ 1 W →
      (∀ x, ‖deriv W x - deriv X x‖ ≤ ε) → Embedded W := by
  obtain ⟨m,p,q⟩ := h.chord
  refine ⟨m/2,half_pos p,fun W t d e => ⟨t,d,m-m/2,by linarith,?_⟩⟩
  exact q.stable (h.reg.differentiable (by decide)) (d.differentiable (by decide)) e

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Embedded.simple
#print axioms MigrationGeometry.Carrier.Gap.Embedded.length_pos
#print axioms MigrationGeometry.Carrier.Gap.Embedded.perturb
