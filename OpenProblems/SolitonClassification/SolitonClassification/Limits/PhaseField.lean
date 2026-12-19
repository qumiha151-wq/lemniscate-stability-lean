import SolitonClassification.Limits.RepeatLoad

/-! # The exact three-dimensional equation with phase as independent variable -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

/-- Components in order: two stress-frame loads, normalized stress, and
the two constant coefficients of the similarity generator. -/
abbrev State := ℝ × ℝ × ℝ × ℝ × ℝ

def X (z : State) := z.1
def Y (z : State) := z.2.1
def W (z : State) := z.2.2.1
def A (z : State) := z.2.2.2.1
def B (z : State) := z.2.2.2.2

def triple (x y w : ℝ) : State := (x,y,w,0,0)
def load (m v : ℝ) (z : State) := -X z*v-Y z*m^2
def speed (ε m v : ℝ) (z : State) := √(W z)-ε*m*load m v z/W z
def raw (m v : ℝ) (z : State) := triple
  (A z*m^2+B z*v+Y z*(m^2*load m v z/W z))
  (B z*m^2-A z*v-X z*(m^2*load m v z/W z))
  (v*load m v z)
def field (ε m v : ℝ) (z : State) :=
  (speed ε m v z)⁻¹ • raw m v z
def mean (z : State) := (√(W z))⁻¹ • triple
  (γ*A z-Y z^2/(3*W z)) (γ*B z+X z*Y z/(3*W z)) (-2*X z/3)

theorem scale_split {ε m v : ℝ} {z : State} (p : 0<W z) (a : speed ε m v z≠0) :
    field ε m v z=field 0 m v z+
      ε • ((m*load m v z/(W z*√(W z))) • field ε m v z) := by
  have j := Real.sqrt_pos.mpr p
  have i : field 0 m v z=(√(W z))⁻¹ • raw m v z := by simp [field,speed]
  rw [i,field,smul_smul,smul_smul,←add_smul]
  congr 1
  unfold speed at *
  have b : √(W z)*W z-ε*m*load m v z ≠ 0 :=
    sub_ne_zero.mpr fun h => a (sub_eq_zero.mpr ((eq_div_iff p.ne').mpr h))
  field_simp
  ring

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.scale_split
