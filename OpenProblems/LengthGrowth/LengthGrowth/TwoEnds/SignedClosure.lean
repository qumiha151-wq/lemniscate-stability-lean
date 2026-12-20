import LengthGrowth.ActualFlow.ArcExpand
import LengthGrowth.ActualFlow.TurningJoin

/-! # Two closure conditions in signed arclength, including the left endpoint orientation -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows LengthGrowth.RotatingFront.Rows.Join

open Real

variable {a : Profile} {M L R : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

def bend (s : ℝ) (k : ℝ → ℝ) := ∫ x in (0:ℝ)..s, k x

def readings (L : ℝ) (k : ℝ → ℝ) : ℝ × ℝ := (bend L k, position L k)

def required (n : ℤ) (M : ℝ) (k : ℝ → ℝ) : ℝ × ℝ :=
  (bend (-M) k + n*π, cos (n*π)*position (-M) k)

/-- The change needed at the right endpoint if the left arc is held fixed. -/
def deficit (n : ℤ) (M L : ℝ) (k : ℝ → ℝ) := required n M k - readings L k

def Matched (n : ℤ) (M L : ℝ) (k : ℝ → ℝ) : Prop :=
  bend L k - bend (-M) k = n*π ∧ position L k = cos (n*π)*position (-M) k

theorem exact_iff : Matched n M L k ↔ deficit n M L k = 0 := by
  rw [deficit,sub_eq_zero,Prod.ext_iff]
  unfold required readings Matched
  simp only
  constructor
  · rintro ⟨u,v⟩
    exact ⟨by linarith,v.symm⟩
  rintro ⟨u,v⟩
  exact ⟨by linarith,v.symm⟩

def back (k : ℝ → ℝ) (x : ℝ) := -k (-x)

theorem bend_back (M : ℝ) (k : ℝ → ℝ) : bend (-M) k = bend M (back k) := by
  rw [bend,bend]
  simp only [back, intervalIntegral.integral_neg,intervalIntegral.integral_comp_neg,neg_zero,
    intervalIntegral.integral_symm (a:=-M) (b:=0)]

theorem phase_back (M : ℝ) (k : ℝ → ℝ) (x : ℝ) :
    phase (-M) k (-x) = phase M (back k) x := by
  unfold phase back
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_neg,
    intervalIntegral.integral_symm (a:=-M) (b:=-x)]

theorem position_back (M : ℝ) (k : ℝ → ℝ) :
    position (-M) k = -position M (back k) := by
  have q := intervalIntegral.integral_comp_neg (a:=0) (b:=M)
    (fun x => cos (phase (-M) k x))
  simp only [neg_zero,phase_back] at q
  unfold position
  rw [q,intervalIntegral.integral_symm (a:=-M) (b:=0)]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.exact_iff
#print axioms LengthGrowth.TwoEnds.bend_back
#print axioms LengthGrowth.TwoEnds.phase_back
#print axioms LengthGrowth.TwoEnds.position_back
