import LengthGrowth.TwoEnds.PulseRows

/-! # Control fields are real, supported and invisible to the center traces -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

variable {w η A B M N : ℝ} {ψ φ : ℝ → ℝ}

variable {P : Loads → PairFields → Prop}

variable {S : Loads →L[ℝ] PairFields}
variable (p : Side a l D) (q : Side a m D)

variable (W : Pulses l M N a.w η)

variable {i : ℕ} {t x : ℝ} {z : Targets}

namespace PulseRows
variable {p : Side a l D} {W : Pulses l M N a.w η} {kη : η < 1/8}
variable (V : PulseRows p W kη)

theorem reads (z : Targets) (i : Fin 5) : Reads (V.X z i) (castWave p W z i) := by
  filter_upwards [V.matchRows z,half_pos] with t e ht
  rw [e]
  exact V.slice z t ht.le i

theorem real (z : Targets) (i : Fin 5) : Edge.realLoad (V.X z i) = V.X z i := by
  apply Edge.realLoad_eq
  filter_upwards [V.reads z i] with t ht
  apply half_real.mpr
  filter_upwards [ht] with x hx
  rw [hx,castWave,Complex.ofReal_re]

theorem support (hl : 1 ≤ l) (hw : 0 ≤ a.w) (z : Targets) (i : Fin 5) :
    Supported (lengthAt l a.w) (V.X z i) := by
  filter_upwards [V.reads z i,half_pos] with t hs ht
  filter_upwards [hs] with x hx h
  rw [hx,castWave,wave_zero p W hl hw z i ht.le (.inr h),Complex.ofReal_zero]

theorem core_zero (hl : 1 ≤ l) (hw : 0 ≤ a.w) (z : Targets) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, ∀ i : Fin 5, x ≤ lengthAt l a.w t/4 →
      V.X z i t x = (0 : H) x := by
  filter_upwards [ae_all_iff.mpr (V.reads z),half_pos] with t e ht
  filter_upwards [ae_all_iff.mpr e,Lp.coeFn_zero ℂ 2 half] with x hx hz
  intro i h
  rw [hx,castWave,wave_zero p W hl hw z i ht.le (.inl h),Complex.ofReal_zero,hz]
  rfl

theorem origin (hl : 5 ≤ l) (hw : 0 ≤ a.w) (z : Targets) :
    ∀ᵐ t ∂half, ∀ i, boundary (sectionJet (V.X z) t) i = 0 := by
  filter_upwards [V.core_zero (by linarith) hw z] with t ht
  intro i
  have b : start (V.X z i.castSucc t) (V.X z i.succ t) = start 0 0 := by
    apply start_local
    filter_upwards [ht] with x e hx
    have v : x ≤ lengthAt l a.w t/4 := by linarith [length_min hw l t]
    exact ⟨e i.castSucc v,e i.succ v⟩
  have e := rep_add 0 0 0 0 0 le_rfl
  rw [zero_add,rep,eq_comm,add_eq_left] at e
  exact (congrArg (fun y => y + prim (V.X z i.succ t) 0) b).trans (by
    simpa [prim] using e)

end PulseRows
end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.PulseRows.real
#print axioms LengthGrowth.TwoEnds.Closing.PulseRows.support
#print axioms LengthGrowth.TwoEnds.Closing.PulseRows.core_zero
#print axioms LengthGrowth.TwoEnds.Closing.PulseRows.origin
