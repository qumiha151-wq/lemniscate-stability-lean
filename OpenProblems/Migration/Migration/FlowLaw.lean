import Migration.FlowLabel

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (c : Clock) (l : Label) (Y : ℝ → ℝ → E) (t : ℝ)

def P (x : ℝ) := deriv (Y (c.t t)) x
def F (x : ℝ) := (‖P c Y t x‖ ^ 2)⁻¹ • P c Y t x
def G (q : ℝ) := deriv (pull c l Y t) q
def D (q : ℝ) := l.m t q / ‖G c l Y t q‖ ^ 2
def W (q : ℝ) := D c l Y t q • G c l Y t q

structure Slice (V H : ℝ → E) : Prop where
  joint : ∀ q, Total Y (c.t t) (l.a t q) (V (l.a t q)) (P c Y t (l.a t q))
  immersion : ∀ q, P c Y t (l.a t q) ≠ 0
  stress : ∀ q, HasDerivAt (F c Y t) (H (l.a t q)) (l.a t q)

namespace Slice
variable {c l Y t} {V H : ℝ → E} (p : Slice c l Y t V H) (q : ℝ)
include p

theorem tangent :
    G c l Y t q = (c.A t)⁻¹ • (l.m t q • P c Y t (l.a t q)) :=
  (space c l t q (p.joint q)).deriv

theorem rate : D c l Y t q =
    c.A t ^ 2 / (l.m t q * ‖P c Y t (l.a t q)‖ ^ 2) := by
  have a := c.pos t
  have m := l.pos t q
  have g := norm_pos_iff.mpr (p.immersion q)
  rw [D,p.tangent,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr a),abs_of_pos m]
  field_simp

theorem moment :
    W c l Y t q = c.A t • F c Y t (l.a t q) := by
  have a := c.pos t
  have m := l.pos t q
  have g := norm_pos_iff.mpr (p.immersion q)
  simp only [W,F,p.tangent,p.rate,smul_smul]
  congr 1
  field_simp

theorem dw : HasDerivAt (W c l Y t)
    (c.A t • (l.m t q • H (l.a t q))) q := by
  rw [show W c l Y t = fun z => c.A t • F c Y t (l.a t z) from funext p.moment]
  exact ((p.stress q).scomp q (l.space t q)).const_smul _

theorem flux :
    D c l Y t q • deriv (W c l Y t) q =
      c.A t ^ 3 • ((‖P c Y t (l.a t q)‖ ^ 2)⁻¹ • H (l.a t q)) := by
  have a := c.pos t
  have m := l.pos t q
  have g := norm_pos_iff.mpr (p.immersion q)
  simp only [(p.dw q).deriv,p.rate,smul_smul]
  congr 1
  field_simp

theorem law :
    V (l.a t q) = -((‖P c Y t (l.a t q)‖ ^ 2)⁻¹ • H (l.a t q)) ↔
    deriv (fun u => pull c l Y u q) t + c.α t • pull c l Y t q - l.β t q • G c l Y t q =
      -(D c l Y t q • deriv (W c l Y t) q) := by
  rw [(time c l t q (p.joint q)).deriv,p.flux,p.tangent]
  have h (w x y : E) : w-x+y+x-y=w := by abel
  rw [h,← smul_neg (c.A t ^ 3)]
  exact (smul_right_injective E (pow_ne_zero 3 (c.pos t).ne')).eq_iff.symm

end Slice

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Slice.rate
#print axioms MigrationGeometry.Chart.Slice.law
