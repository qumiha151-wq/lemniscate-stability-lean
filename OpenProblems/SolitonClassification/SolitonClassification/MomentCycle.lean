import SolitonClassification.MomentRational

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {L A : ℝ} {f g : ℝ → ℝ}

/-- A periodic primitive with only a one-sided differential bound. -/
theorem cycle_drop (hl : 0<L) (p : Function.Periodic f L)
    (d : ∀ t, HasDerivAt f (g t) t) (a : 0≤A) (v : ∀ t, -A≤g t) (s t : ℝ) :
    f s-f t ≤ A*L := by
  have q : Function.Periodic (fun x => f (s+x)) L := by
    intro x
    simp only [←add_assoc,p _]
  obtain ⟨r,hr,h⟩ := q.exists_mem_Ico₀ hl (t-s)
  simp only [add_sub_cancel] at h
  obtain ⟨u,_,e⟩ := between_value d s (s+r)
  rw [add_sub_cancel_left] at e
  rw [h]
  linarith [mul_le_mul_of_nonneg_left (v u) hr.1,
    mul_le_mul_of_nonneg_left hr.2.le a]

theorem cycle_spread (hl : 0<L) (p : Function.Periodic f L)
    (d : ∀ t, HasDerivAt f (g t) t) (a : 0≤A) (v : ∀ t, |g t|≤A) (s t : ℝ) :
    |f s-f t| ≤ A*L := by
  have q := cycle_drop hl p d a (fun t => (abs_le.mp (v t)).1)
  exact abs_le.mpr ⟨by linarith [q t s],q s t⟩

theorem cycle_top (hl : 0<L) (p : Function.Periodic f L) (c : Continuous f) :
    ∃ s, ∀ t, f t≤f s := by
  obtain ⟨s,_,h⟩ := isCompact_Icc.exists_isMaxOn (s:=Icc 0 L)
    ⟨0,le_rfl,hl.le⟩ c.continuousOn
  refine ⟨s,fun t => ?_⟩
  obtain ⟨r,hr,e⟩ := p.exists_mem_Ico₀ hl t
  rw [e]
  exact h ⟨hr.1,hr.2.le⟩

theorem cycle_zero (hl : 0<L) (p : Function.Periodic f L)
    (d : ∀ t, HasDerivAt f (g t) t) :
    ∃ s, g s=0 := by
  obtain ⟨s,h⟩ := cycle_top hl p (continuous_iff_continuousAt.mpr (fun t => (d t).continuousAt))
  exact ⟨s,(show IsLocalMax f s from Eventually.of_forall h).hasDerivAt_eq_zero (d s)⟩

namespace Marked
variable (m : Marked)
theorem unit_bounds (t : ℝ) : |m.curve.tx t| ≤ 1 ∧ |m.curve.ty t| ≤ 1 := by
  have e:=m.curve.unit t
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (m.curve.ty t),sq_nonneg (m.curve.tx t)]

theorem position_bound {m : Marked} (h : m.Anchored) (t : ℝ) :
    |m.curve.x t| ≤ m.curve.period ∧ |m.curve.y t| ≤ m.curve.period := by
  constructor
  · simpa only [h.x,sub_zero,one_mul] using cycle_spread m.curve.period_pos m.curve.periodic_x
      m.curve.dx zero_le_one (fun s => (m.unit_bounds s).1) t 0
  · simpa only [h.y,sub_zero,one_mul] using cycle_spread m.curve.period_pos m.curve.periodic_y
      m.curve.dy zero_le_one (fun s => (m.unit_bounds s).2) t 0

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.cycle_drop
#print axioms ClosedSimilarity.ShapeMoments.cycle_top
#print axioms ClosedSimilarity.ShapeMoments.cycle_zero
#print axioms ClosedSimilarity.ShapeMoments.Marked.position_bound
