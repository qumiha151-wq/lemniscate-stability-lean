import SolitonClassification.Sheets.OrdinaryCrossing

/-! # The scaled angular error vanishes jointly near the crossing center -/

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

variable {s : Series} {θ : ℝ} {a d β : ℕ → ℝ} {z : Frame}

def Focused (s : Series) (a d β : ℕ → ℝ) :=
  Tendsto (fun n => s.H n*((s.atFrame a d n).2-β n)) atTop (𝓝 0)

theorem focus_same (s : Series) (a d : ℕ → ℝ) :
    s.Focused a d (fun n => (s.atFrame a d n).2) := by
  simp only [Focused,sub_self,mul_zero]
  exact tendsto_const_nhds

theorem Located.angular (h : s.Located θ a d β z) (w : s.Focused a d β) :
    Tendsto (fun x => s.H x.1*s.offset a d β x.1 x.2) (focus 0) (𝓝 0) := by
  obtain ⟨V,u⟩ := response_at h.sample h.state h.live 0
  have i := u.comp (at_focus 0)
  have y : V=0 := by
    refine tendsto_nhds_unique i ?_
    simpa only [Function.comp_def,seen_zero,sub_self,smul_zero] using!
      (show Tendsto (fun _ : ℕ => (0:Frame)) atTop (𝓝 0) from tendsto_const_nhds)
  rw [y] at u
  have r := u.snd_nhds.add ((show Tendsto _ _ _ from w).comp tendsto_fst)
  change Tendsto (fun x => s.H x.1*((s.seen a d x.1 x.2).2-(s.atFrame a d x.1).2)+
    s.H x.1*((s.atFrame a d x.1).2-β x.1)) (focus 0) (𝓝 (0+0)) at r
  rw [zero_add] at r
  exact r.congr fun x => by unfold offset;ring

theorem Located.angular_sine (h : s.Located θ a d β z) (w : s.Focused a d β) :
    Tendsto (fun x => s.H x.1*sin (s.offset a d β x.1 x.2)) (focus 0) (𝓝 0) := by
  have b := (continuousAt_dslope_same.mpr (Real.hasDerivAt_sin 0).differentiableAt).tendsto
  have m := (h.angular w).mul (b.comp (offset_limit h.sample h.state h.live h.aligned 0))
  rw [zero_mul] at m
  apply m.congr
  intro x
  have e := sub_smul_dslope Real.sin 0 (s.offset a d β x.1 x.2)
  simp only [sub_zero,sin_zero,smul_eq_mul] at e
  rw [Function.comp_apply,mul_assoc,e]

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Located.angular
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Located.angular_sine
