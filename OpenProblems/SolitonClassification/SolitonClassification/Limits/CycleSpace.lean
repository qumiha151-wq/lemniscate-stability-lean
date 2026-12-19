import SolitonClassification.Limits.ShortRigidity
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # The Banach algebra of continuous real functions on the oscillator circle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

instance cyclePositive : Fact (0<cycle) := ⟨cycle_pos⟩
abbrev Wave := C(AddCircle cycle,ℝ)

def atPhase (f : Wave) (x : ℝ) := f x

theorem at_c (f : Wave) : Continuous (atPhase f) :=
  f.continuous.comp (AddCircle.continuous_mk' cycle)

theorem at_p (f : Wave) : Function.Periodic (atPhase f) cycle := by
  intro t
  rw [atPhase,atPhase,AddCircle.coe_add_period]

theorem at_bound (f : Wave) (x : ℝ) : ‖atPhase f x‖≤‖f‖ := f.norm_coe_le_norm _

theorem representative (t : AddCircle cycle) : ∃ x∈Ico 0 cycle, (x:AddCircle cycle)=t := by
  use ((AddCircle.equivIco cycle 0) t).val
  exact ⟨by simpa only [zero_add] using ((AddCircle.equivIco cycle 0) t).property,
    AddCircle.coe_equivIco⟩

theorem wave_ext {f g : Wave} (h : ∀ x, atPhase f x=atPhase g x) : f=g := by
  ext t
  obtain ⟨x,_,rfl⟩ := representative t
  exact h x

def roll (f : ℝ → ℝ) (c : Continuous f) (h : Function.Periodic f cycle) : Wave :=
  ⟨h.lift,(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples cycle)).continuous_iff.mpr c⟩

theorem roll_at {f : ℝ → ℝ} {c : Continuous f} {h : Function.Periodic f cycle} (x : ℝ) :
    atPhase (roll f c h) x=f x := h.lift_coe x

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.wave_ext
#print axioms ClosedSimilarity.Limits.Branch.roll_at
