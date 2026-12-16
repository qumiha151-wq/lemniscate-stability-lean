import CentroidEscape.ShortHull

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-- One time step runs from -1 to 1 in x. Physical time is H*x plus a shift.
    All constants in the finite test are integers. -/
def S : ℤ := 10^44
def num : ℤ := 74949774015914911233853776057
def den : ℤ := 48*10^28
def scale : ℤ := 16*S^3*num
def H : ℝ := (num:ℝ)/den
def step := 2*H

theorem s_pos : 0 < (S:ℝ) := by norm_num [S]
theorem num_pos : 0 < (num:ℝ) := by norm_num [num]
theorem den_pos : 0 < (den:ℝ) := by norm_num [den]
theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale,S,num]
theorem H_range : 3/20 < H ∧ H < 5/32 := by norm_num [H,num,den]

abbrev Segment := Fin 7 → Row
abbrev Node := Fin 7 → ℤ
namespace Segment
open Pack
variable (p : Segment)

def pos (x : ℝ) : WeightedState := fun i => Row.val (p i) x / S
def rate (x : ℝ) : WeightedState := fun i => Row.slope (p i) x * den / (num*(S:ℝ))
def edge (n : ℤ) : Node := fun i => Row.horner (p i) n

def raw {R : Type} [Mul R] [Sub R] (l : ℤ → R) (z : Fin 7 → R) : Fin 7 → R :=
  ![l (64*S^2)*z 2, l (64*S^2)*z 3, l (-256*S)*z 4*z 3,
    l (256*S)*z 4*z 2, l (64*S^2)*z 5,
    l S*(z 0*z 3-z 1*z 2)-l 512*z 4*z 4*z 4, l (16*S^2)*z 0]

def defect (i : Fin 7) :=
  lit (16*den*S^2)*(Row.packed (p i)).2 -
    lit num * raw lit (fun j => (Row.packed (p j)).1) i

/-- Strictly inside the box used by the diagonal energy estimate.
    The moment does not enter the vector field. -/
def limit : Fin 7 → ℕ := ![1500,2300,270,270,210,90,0]

def checked (i : Fin 7) : Prop :=
  let a := p.defect i
  (i = 6 ∨ 1000 * Row.bound (p i) ≤ limit i * S.natAbs) ∧
  2*a.height < base.natAbs ∧
  load 156 a.value * 10^35 ≤ scale.natAbs

instance (i : Fin 7) : Decidable (p.checked i) := by unfold checked; infer_instance

def Valid (u v : Node) : Prop :=
  ∀ i : Fin 7, p.edge (-1) i=u i ∧ p.edge 1 i=v i ∧ p.checked i

instance (u v : Node) : Decidable (p.Valid u v) := by unfold Valid; infer_instance

theorem edges (n : ℤ) (i : Fin 7) : p.pos n i = (p.edge n i:ℝ)/S := by
  rw [pos,Row.at_int,edge]

end Segment

end CentroidEscape.Short
#print axioms CentroidEscape.Short.Segment.edges
