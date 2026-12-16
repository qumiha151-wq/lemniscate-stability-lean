import CentroidEscape.ShortTables

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-- An exact chain of abutting polynomial segments. The middle nodes
    need not be included in the statement of the final theorem. -/
inductive Chain : ℕ → Node → Node → Prop where
  | start (u : Node) : Chain 0 u u
  | append {n : ℕ} {u v w : Node} (before : Chain n u v) (p : Segment)
      (h : p.Valid v w) : Chain (n+1) u w

/-- Join chains without reevaluating any polynomial. -/
theorem Chain.join {m n : ℕ} {u v w : Node} (p : Chain m u v) (q : Chain n v w) :
    Chain (m+n) u w := by
  induction q with
  | start => exact p
  | append _ a h ih => exact (ih p).append a h

def nodeValue (q : Node) : WeightedState := fun i => (q i:ℝ)/S

theorem Segment.left (p : Segment) {u v : Node} (a : p.Valid u v) :
    p.pos (-1) = nodeValue u := by
  ext i
  simpa only [Int.cast_neg,Int.cast_one,(a i).1,nodeValue] using p.edges (-1) i

theorem Segment.right (p : Segment) {u v : Node} (a : p.Valid u v) :
    p.pos 1 = nodeValue v := by
  ext i
  simpa only [Int.cast_one,(a i).2.1,nodeValue] using p.edges 1 i

end CentroidEscape.Short
#print axioms CentroidEscape.Short.Chain.join
#print axioms CentroidEscape.Short.Segment.left
#print axioms CentroidEscape.Short.Segment.right
