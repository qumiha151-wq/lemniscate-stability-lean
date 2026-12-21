import LengthGrowth.TwoEnds.UniformClosing

/-! # Exact inner and outer support of all pulse derivatives -/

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

def wave (z : Targets) (i : ℕ) (t x : ℝ) : ℝ :=
  exp (η*t) * Join.modeJet l a.w p.offset W.first W.second z i t x

theorem wave_cont (z : Targets) (hi : i ≤ 4) :
    Continuous (Function.uncurry (wave p W z i)) :=
  (continuous_const.mul continuous_fst).rexp.mul (W.modes.mode_cont p.offset z i hi)

theorem wave_zero (hl : 1 ≤ l) (hw : 0 ≤ a.w) (z : Targets) (i : ℕ)
    (ht : 0 ≤ t) (hx : x ≤ lengthAt l a.w t/4 ∨ lengthAt l a.w t ≤ x) :
    wave p W z i t x = 0 := by
  rw [lengthAt,max_eq_left ht] at hx
  have o : l + a.w*t - x < l/4 ∨ l/2 < l + a.w*t - x := by
    rcases hx with b | b
    · right
      linarith [mul_nonneg hw ht]
    · left
      linarith
  rw [wave,Join.modeJet,fastSpace,spaceTerm,fast_jet,transported_jet,
    (W.modes.mass.outside _ o).iteratedDeriv_eq i,
    (W.modes.normalized.outside _ o).iteratedDeriv_eq i]
  simp

theorem wave_strong (hl : 1 ≤ l) (hw : 0 ≤ a.w) (hu : a.w ≤ 1) :
    Modes l M N a.w (1/8) W.first W.second :=
  ⟨W.modes.mass,W.modes.normalized,W.modes.mass.control hl hw hu le_rfl,
    W.modes.normalized.control hl hw hu le_rfl⟩

def height (D M N : ℝ) := M + (2+D)*N

theorem height_nn (d : 0 ≤ D) (b : 0 ≤ M) (c : 0 ≤ N) : 0 ≤ height D M N := by
  unfold height
  positivity

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.wave_zero
#print axioms LengthGrowth.TwoEnds.Closing.wave_cont
#print axioms LengthGrowth.TwoEnds.Closing.wave_strong
