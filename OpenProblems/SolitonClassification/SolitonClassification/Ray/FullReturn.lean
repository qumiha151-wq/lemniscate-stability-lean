import SolitonClassification.Ray.IncomingSign

/-! # No early zero and the exact limiting path on the full positive component -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem endTime_pos : 0 < endTime := div_pos (by norm_num) γ_pos

theorem height_cont : Continuous waveHeight := by unfold waveHeight; fun_prop
namespace Departure

variable {z : ℕ → Motion} {Y W : ℝ → ℂ} (h : Departure z Y W)
include h

theorem positive {t : ℝ} (i : t ∈ Ioo 0 endTime) : 0 < ‖W t‖ := by
  obtain ⟨b,p,w⟩ := h.start
  by_contra! low
  have e := le_antisymm low (norm_nonneg _)
  have j : b < t := by
    by_contra! k
    exact (w t ⟨i.1,k⟩).ne e.symm
  let K := Icc b t ∩ {s | ‖W s‖ = 0}
  have c : IsCompact K := isCompact_Icc.inter_right (isClosed_eq h.wc.norm continuous_const)
  obtain ⟨r,⟨v,k⟩,m⟩ := c.exists_isMinOn
    (show K.Nonempty from ⟨t,right_mem_Icc.mpr j.le,e⟩) continuousOn_id
  have y := p.trans_le v.1
  have pos (s) (a : s ∈ Ioo 0 r) : 0 < ‖W s‖ := by
    rcases le_total s b with l | l
    · exact w s ⟨a.1,l⟩
    refine lt_of_le_of_ne (norm_nonneg _) (fun z => ?_)
    have u : r ≤ s := m (show s ∈ K from ⟨⟨l,a.2.le.trans v.2⟩,z.symm⟩)
    exact a.2.not_ge u
  have u : closure (Ioo 0 r) ⊆ {a | ‖W a‖ = waveHeight a} :=
    closure_minimal (fun a l => (h.incoming
      (fun s f => pos s ⟨f.1,f.2.trans_lt l.2⟩) l.1).2) (isClosed_eq h.wc.norm height_cont)
  rw [closure_Ioo y.ne] at u
  have l : ‖W r‖ = waveHeight r := u (right_mem_Icc.mpr y.le)
  exact (height_pos (show r ∈ Ioo 0 endTime from ⟨y,v.2.trans_lt i.2⟩)).ne
    ((show ‖W r‖ = 0 from k).symm.trans l)

theorem profile {t : ℝ} (j : t ∈ Icc 0 endTime) :
    Y t = (↑(1-γ*t):ℂ)*Y 0 ∧ W t = -(waveHeight t:ℂ)*Y 0 := by
  have c : closure (Ioo 0 endTime) ⊆
      {s | Y s = (↑(1-γ*s):ℂ)*Y 0} ∩ {s | W s = -(waveHeight s:ℂ)*Y 0} :=
    closure_minimal (fun s i => h.formula
      (fun t k => h.positive ⟨k.1,k.2.trans_lt i.2⟩) i.1)
      ((isClosed_eq h.yc (by fun_prop)).inter
        (isClosed_eq h.wc (by have := height_cont; fun_prop)))
  rw [closure_Ioo endTime_pos.ne] at c
  exact c j

end Departure

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Departure.positive
#print axioms ClosedSimilarity.Limits.Ray.Departure.profile
