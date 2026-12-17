import SolitonClassification.Contact.Projection
import SolitonClassification.Contact.Identity
import SolitonClassification.Contact.Rolle
import SolitonClassification.Contact.Coefficients

/-! The thirteen rows governing differences and their absolute row sums. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

namespace Explicit

namespace State

def cubic (x y : State) := (x.k^2+x.k*y.k+y.k^2)*(1/2)

def error (x y : State) (l : Chain.Vector) :=
  x.h⁻¹*(x.k*l 3+y.w*l 1)+x.tilt y*y.p*l 0

def values (x y : State) : Chain.Vector
  | 0 => x.y-y.y
  | 1 => x.k-y.k
  | 2 => x.v-y.v
  | 3 => x.w-y.w
  | 4 => x.b-y.b-x.k*(x.u-y.u)
  | i+5 => x.data.response (x.u-y.u) (x.a-y.a) i

def advance (x : State) (l : Chain.Vector) (i : ℕ) :=
  if i=7 then x.data.linear (fun j => l (j+5)) else l (i+6)

/-- The pivot in rows 1 through 11 is plus or minus the reciprocal
of the horizontal component. The final row closes at order eight. -/
def rows (x y : State) (l : Chain.Vector) : Chain.Vector
  | 0 => l 1
  | 1 => x.h⁻¹*l 2 + x.tilt y*y.v*l 0
  | 2 => x.h⁻¹*(-l 3 - x.cubic y*l 1) + x.tilt y*y.second*l 0
  | 3 => x.h⁻¹*(l 4 - y.u*l 1) + x.tilt y*y.q*l 0
  | 4 => -(x.h⁻¹*l 5) - x.k*x.error y l
  | i+5 => x.h⁻¹*x.advance l i + x.data.jet (i+1)*x.error y l

def field (x y : ℝ → State) (μ : ℝ) : Chain.Field :=
  fun t l i => μ*(x t).rows (y t) l i

theorem ahead (x y : State) (i : ℕ) :
    x.advance (x.values y) i=x.data.response (x.u-y.u) (x.a-y.a) (i+1) := by
  unfold advance
  split
  · subst i
    exact (x.data.relation _ _).symm
  · rfl

theorem linearity (x y : State) (l r : Chain.Vector) (c : ℝ) (i : ℕ) :
    x.rows y (Chain.mix l r c) i=x.rows y l i-c*x.rows y r i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 => simp only [rows,error,Chain.mix] <;> ring
  | i+5 =>
    simp only [rows,advance,error,Data.linear,Chain.mix]
    split <;> ring

theorem links (x y : State) (h : x.Range) (l : Chain.Vector) (i : ℕ)
    (u : i+1<13) (e : ∀ j ≤ i, l j=0) : x.rows y l i=0 ↔ l (i+1)=0 := by
  have a := h.positive.ne'
  match i with
  | 0 => rfl
  | 1 => simp [rows,e 0 (by decide),a]
  | 2 => simp [rows,e 0 (by decide),e 1 (by decide),a]
  | 3 => simp [rows,e 0 (by decide),e 1 (by decide),a]
  | 4 => simp [rows,error,e 0 (by decide),e 1 (by decide),e 3 (by decide),a]
  | i+5 =>
    have j : i≠7 := by omega
    simp [rows,error,advance,j,e 0 (by omega),e 1 (by omega),e 3 (by omega),a]

end State

end Explicit

end

section

namespace Explicit

open Estimate
namespace State
variable {x y : State} {M : ℝ} {l : Chain.Vector}

theorem Range.cubic (u : x.Range) (v : y.Range) : |x.cubic y|≤1/24 := by
  exact (bm (ba (ba (bp u.k) (bm u.k v.k)) (bp v.k)) (bc (by norm_num))).trans (by norm_num)

theorem Range.error (u : x.Range) (v : y.Range) (m : 0≤M) (w : ∀ j<13, |l j|≤M) :
    |x.error y l|≤1/4*M := by
  apply le_trans (ba (bm u.ih (ba (bm u.k (w 3 (by decide))) (bm v.w (w 1 (by decide)))))
    (bm (bm (u.tilt_cap v) v.p) (w 0 (by decide))))
  linarith only [m]

theorem Range.advance (u : x.Range) (m : 0≤M) (w : ∀ j<13, |l j|≤M)
    (i : ℕ) (a : i<8) : |x.advance l i|≤M := by
  rw [State.advance]
  split
  · exact u.small.linear m (fun j p => w _ (by omega))
  · exact w _ (by omega)

theorem Range.bound (u : x.Range) (v : y.Range) (m : 0≤M) (w : ∀ j<13, |l j|≤M)
    (i : ℕ) (a : i<13) : |x.rows y l i|≤5/4*M := by
  have j := u.tilt_cap v
  have k := u.error v m w
  have c := u.ih
  have z := w 0 (by decide)
  have o := w 1 (by decide)
  match i with
  | 0 => exact o.trans (by linarith only [m])
  | 1 => exact (ba (bm c (w 2 (by decide))) (bm (bm j v.v) z)).trans (by linarith only [m])
  | 2 =>
    apply le_trans (ba (bm c (bs (bn (w 3 (by decide))) (bm (u.cubic v) o)))
      (bm (bm j v.second) z))
    linarith only [m]
  | 3 =>
    apply le_trans (ba (bm c (bs (w 4 (by decide)) (bm v.u o))) (bm (bm j v.q) z))
    linarith only [m]
  | 4 =>
    exact (bs (bn (bm c (w 5 (by decide)))) (bm u.k k)).trans (by linarith only [m])
  | i+5 =>
    apply le_trans (ba (bm c (u.advance m w i (by omega))) (bm (u.small.jet (i+1) (by omega)) k))
    linarith only [m]

end State

end Explicit

end

end ClosedSimilarity.ShapeMoments.Contact
