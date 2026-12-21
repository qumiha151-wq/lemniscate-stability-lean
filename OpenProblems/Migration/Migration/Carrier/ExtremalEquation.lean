import Migration.Carrier.NonzeroLimit

/-! # The maximizing limit solves the classical eigenvalue equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable {V W : Jet} {s t : ℝ}
variable {A : ℕ → Jet} {f : ℝ → ℝ}

theorem Maximizing.equation (h : Maximizing A) (j : W.Centered)
    (e : TendstoUniformly (fun n => (A n).v) W.J atTop) (s : ℝ) :
    W.v s + best*W.J s = 0 := by
  obtain ⟨D,p,b⟩ := point_bound
  have a := uniform_mass W.cJ (fun n => (A n).cv) e
  have v := (tendsto_const_nhds (x := D*2)).mul (a.add h.shiftError_small)
  rw [add_zero,mul_zero] at v
  have t := ((tendsto_const_nhds (x := W.v s)).add
    ((tendsto_const_nhds (x := best)).mul (e.tendsto_at s))).pow 2
  suffices (W.v s + best*W.J s)^2 ≤ 0 by nlinarith
  apply le_of_tendsto_of_tendsto t v
  apply Eventually.of_forall
  intro n
  have k := b _ (j.mix (h.unit n).1 1 best) s
  rw [show (W.mix (A n) 1 best).v s = W.v s + best*(A n).v s by simp [mix]] at k
  have w : (W.mix (A n) 1 best).J = fun s =>
      W.J s - (A n).v s + (A n).shiftError s := by
    funext r
    rw [mix_J,shiftError]; ring
  rw [w] at k
  have l : Continuous (A n).shiftError := (A n).cv.add (continuous_const.mul (A n).cJ)
  apply k.trans
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mass_add (W.cJ.sub (A n).cv) l) p.le

def ground := -best⁻¹

theorem ground_neg : ground < 0 := neg_neg_of_pos (inv_pos.mpr best_pos)

theorem ground_exists : ∃ W : Jet, W.Centered ∧ W.v ≠ 0 ∧
    ∀ s, W.J s = ground * W.v s := by
  obtain ⟨A,a,d⟩ := deficit_small
  have h : Maximizing A := ⟨a,d⟩
  obtain ⟨f,e⟩ := h.uniform
  obtain ⟨W,j,rfl⟩ := h.preimage e
  have y := h.equation j e
  have p := best_pos
  refine ⟨W,j,?_,?_⟩
  · intro n
    apply h.nonzero e
    funext s
    have k := y s
    rw [n,Pi.zero_apply,zero_add] at k
    exact (mul_eq_zero.mp k).resolve_left p.ne'
  intro s
  unfold ground
  field_simp
  linarith [y s]

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.Maximizing.equation
#print axioms MigrationGeometry.Carrier.Jet.ground_exists
