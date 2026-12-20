import SolitonClassification.Sheets.TwoSidedSpeed

/-! # The actual speed satisfies the required two-sided bound near zero -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Series

open LocalArc
variable {s : Series} {θ : ℝ} {a d β : ℕ → ℝ} {z : Frame}

theorem Located.tame (h : s.Located θ a d β z) (w : s.Focused a d β) (o : ℕ → ℂ) :
    ∀ᶠ x in focus 0, Tame (s.lane θ a d β o x.1) (factor z) (s.H x.1)⁻¹ x.2 := by
  obtain ⟨p,q⟩ := h.quadratic w
  have r := (h.speed o 0).2
  rw [V_at_start,mul_one] at r
  have u := factor_pos h.live
  have i : Icc (factor z/2) (2*factor z) ∈ 𝓝 (factor z) :=
    Icc_mem_nhds (by linarith) (by linarith)
  have e := (show Tendsto Prod.fst (focus 0) atTop from tendsto_fst).eventually h.sample
  filter_upwards [e,p.eventually i,q.abs.eventually_le_const (show |(0:ℝ)|<factor z by simpa),r.eventually i] with x b l m j
  refine tame_speed u (inv_pos.mpr (s.p x.1).Hp) ?_ l m j
  rw [(lane_d (s:=s) (a:=a) (β:=β) (o:=o) h.zero b x.2).1.deriv,exact_speed]

theorem Located.controls (h : s.Located θ a d β z) (w : s.Focused a d β) (o : ℕ → ℂ) :
    ∃ J∈𝓝 (0:ℝ), ∀ᶠ n in atTop,
      Control (s.lane θ a d β o n) J (factor z/12) (2*factor z) (s.H n)⁻¹ ∧
      Control (reverse (s.lane θ a d β o) n) J (factor z/12) (2*factor z) (s.H n)⁻¹ := by
  have m := h.tame w o
  have k := reflect_focus 0
  rw [neg_zero] at k
  obtain ⟨J,i,y⟩ := small_product (P:=fun n x =>
    Tame (s.lane θ a d β o n) (factor z) (s.H n)⁻¹ x ∧
    Tame (s.lane θ a d β o n) (factor z) (s.H n)⁻¹ (-x)) (m.and (k.eventually m))
  have p := h.moving o
  refine ⟨J,i,?_⟩
  filter_upwards [p.diff,p.backwards.diff,y] with n u v b
  exact ⟨control_of_tame u.1 u.2 (fun x j => (b x j).1),
    control_of_tame v.1 v.2 (fun x j => (b x j).2.backwards u.1 u.2)⟩

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Located.tame
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Located.controls
