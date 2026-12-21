import LengthGrowth.TwoEnds.PulseSections

/-! # Vanishing of the nonlocal core and continuity of the three low rows -/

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

theorem isolated (K : ArmModel a) (hl : 5 ≤ l) (hw : 0 ≤ a.w) (z : Targets) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, (core (lengthAt l a.w t) x : ℂ) *
      K.T (lowField (V.X z) t) x = 0 := by
  have hL (t) := hl.trans (length_min hw l t)
  filter_upwards [V.core_zero (by linarith) hw z] with t e
  have h := perturb_local K (x := lowField (V.X z) t) (y := 0)
    (show 1 ≤ lengthAt l a.w t / 4 by linarith [hL t]) (by
      filter_upwards [e] with x hx
      exact fun i h => hx (lowIndex i) h)
  rw [map_zero] at h
  filter_upwards [h,Lp.coeFn_zero ℂ 2 half] with x hx hz
  rcases le_total x (lengthAt l a.w t / 4) with b|b
  · rw [hx b,hz,Pi.zero_apply,mul_zero]
  · rw [Join.core_zero (by linarith [hL t]) (by linarith [hL t]),Complex.ofReal_zero,zero_mul]

def low (z : Targets) (t : ℝ) : LowJet := lowJet (V.path z t)

theorem follows (z : Targets) (q : Forcing) :
    Follows (V.X z,q) (V.low z) := by
  refine ⟨lowJet.continuous.comp (V.cont z),?_⟩
  filter_upwards [V.matchRows z] with t h
  exact fun i => (h (lowIndex i)).symm

theorem low_bound (d : 0 ≤ D) (b : 0 ≤ M) (c : 0 ≤ N) (z : Targets) (t : ℝ) :
    ‖V.low z t‖ ≤ height D M N * (‖z‖ / sqrt l) := by
  have h : 0 ≤ height D M N * (‖z‖ / sqrt l) := by
    have y := height_nn d b c
    positivity
  exact (pi_norm_le_iff_of_nonneg h).mpr fun i =>
    (pi_norm_le_iff_of_nonneg h).mp (V.path_norm z t) (lowIndex i)

end PulseRows
end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.PulseRows.isolated
#print axioms LengthGrowth.TwoEnds.Closing.PulseRows.follows
#print axioms LengthGrowth.TwoEnds.Closing.PulseRows.low_bound
