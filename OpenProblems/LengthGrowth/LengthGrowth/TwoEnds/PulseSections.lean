import LengthGrowth.TwoEnds.PulseCenter

/-! # Spatial Sobolev representatives and both odd end conditions -/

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

theorem continuity (i : Fin 5) (t : ℝ) : Continuous (castWave p W z i t) :=
  Complex.continuous_ofReal.comp ((wave_cont p W z (i := i) (by omega)).uncurry_left t)

theorem segment (i : Fin 4) (A t : ℝ) :
    Segment A (castWave p W z i.castSucc t) (castWave p W z i.succ t) := by
  intro x y _ _ _
  have e : IntervalIntegrable (castWave p W z i.succ t) volume x y := (continuity (p := p) (W := W) (z := z) i.succ t).intervalIntegrable x y
  refine ⟨e,(intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ e).symm⟩
  intro r _
  exact ((W.modes.mode_deriv p.offset z i i.isLt t r).const_mul (exp (η*t))).ofReal_comp

theorem spatial (hl : 5 ≤ l) (hw : 0 ≤ a.w) (z : Targets) :
    ∀ᵐ t ∂half, EndSection (lengthAt l a.w t) (sectionJet (V.X z) t) := by
  filter_upwards [V.origin hl hw z,ae_all_iff.mpr (V.reads z),half_pos] with t e h ht
  let L := lengthAt l a.w t
  have sub : volume.restrict (Ioc 0 L) ≤ half :=
    Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  have lo : 0 ≤ L/4 := by unfold L; linarith [length_min hw l t]
  refine ⟨fun i => castWave p W z i t,
    fun i => ((memLp_congr_ae (h i)).mp (Lp.memLp _)).mono_measure sub,
    fun i => (continuity i.castSucc t).continuousOn,?_,fun i => segment i L t,?_,?_,?_⟩
  · exact ae_mono sub (ae_all_iff.mpr fun i => (h i).symm)
  · intro i
    simp only [e,castWave]
    rw [wave_zero p W (by linarith) hw z _ ht.le (.inl lo),Complex.ofReal_zero]
  · simp only [castWave]
    rw [wave_zero p W (by linarith) hw z _ ht.le (.inr le_rfl),Complex.ofReal_zero]
  · simp only [castWave]
    rw [wave_zero p W (by linarith) hw z _ ht.le (.inr le_rfl),Complex.ofReal_zero]

end PulseRows
end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.PulseRows.segment
#print axioms LengthGrowth.TwoEnds.Closing.PulseRows.spatial
