import Migration.Carrier.TraceSpace.GradedJets

/-! # A factor of inverse damping scale plus perturbation size for third-order products -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TraceSpace

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j k : ℕ}
variable {f g u v W x y z : Wiener.Field a b}

structure Range (L R δ : ℝ) : Prop where
  large : 2 ≤ L
  ratio : 0 < R
  nonnegative : 0 ≤ δ
  small : δ ≤ 1/2

def saving (L δ : ℝ) (i : ℕ) := if i = 3 then L⁻¹ + δ else 1

namespace Range
variable (h : Range L R δ)
include h

theorem one : 1 ≤ L := by linarith [h.large]
theorem pos : 0 < L := zero_lt_one.trans_le h.one

theorem bounds (i : ℕ) : L⁻¹ ≤ saving L δ i ∧ δ ≤ saving L δ i ∧
    0 ≤ saving L δ i ∧ saving L δ i ≤ 1 := by
  have s := h.nonnegative
  have t := h.small
  have l := h.pos
  have k : L⁻¹ ≤ 1/2 := by
    rw [inv_le_iff_one_le_mul₀ l]
    linarith [h.large]
  unfold saving
  split <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith [inv_pos.mpr l]

theorem discount (i : ℕ) : 0 ≤ saving L δ i := (h.bounds i).2.2.1
theorem upper (i : ℕ) : saving L δ i ≤ 1 := (h.bounds i).2.2.2
end Range

end

/-! ## Moving one difference through another factor without losing the critical gain -/

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j k : ℕ}
variable {f g u v W x y z : Wiener.Field a b}

variable (h : Range L R δ)

structure Touched (N : ℤ) (L R δ : ℝ) (i : ℕ) (f : Wiener.Field a b) (A : ℝ) : Prop where
  nn : 0 ≤ A
  bound : Graded N L R i f (A*saving L δ i)

namespace Touched
variable (p : Touched N L R δ i f A)
include p

theorem add (q : Touched N L R δ i g B) : Touched N L R δ i (f+g) (A+B) :=
  ⟨add_nonneg p.nn q.nn,by rw [add_mul]; exact p.bound.add q.bound⟩

theorem sub (q : Touched N L R δ i g B) : Touched N L R δ i (f-g) (A+B) :=
  ⟨add_nonneg p.nn q.nn,by rw [add_mul]; exact p.bound.sub q.bound⟩

theorem conjugate : Touched N L R δ i (star f) A := ⟨p.nn,p.bound.conjugate⟩

include h
theorem plain : Graded N L R i f A :=
  p.bound.enlarge (mul_le_of_le_one_right p.nn (h.upper i))

theorem enlarge (e : A ≤ B) : Touched N L R δ i f B :=
  ⟨p.nn.trans e,p.bound.enlarge (mul_le_mul_of_nonneg_right e (h.discount i))⟩

theorem move (j : ℕ) : Touched N L R δ (i+j) f A := by
  cases j with
  | zero => exact p
  | succ j =>
    have t := ((p.plain h).raise h.ratio.le h.pos).lift h.ratio.le h.one
      (show i+1 ≤ i+(j+1) by omega)
    refine ⟨p.nn,t.enlarge ?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h.bounds _).1 p.nn

theorem smooth (q : Cap N 4 g B) : Touched N L R δ i (f*g) (A*B) :=
  ⟨mul_nonneg p.nn q.nn,(p.bound.smooth h.ratio.le q).enlarge (le_of_eq (by ring))⟩

theorem cross (q : Touched N L R δ j g (B*δ)) (b₀ : 0 ≤ B) :
    Touched N L R δ (i+j) (f*g) (16*A*B) := by
  have a₀ := p.nn
  refine ⟨by positivity,((p.plain h).product h.ratio.le (q.plain h)).enlarge ?_⟩
  rw [show 16*(A*(B*δ))=16*A*B*δ by ring]
  exact mul_le_mul_of_nonneg_left (h.bounds _).2.1 (by positivity)

theorem mixed (u : Cap N 4 x B) (q : Touched N L R δ j (g-x) (B*δ)) :
    Touched N L R δ (i+j) (f*g) (17*A*B) := by
  have a := ((p.move h j).smooth h u).add (p.cross h q u.nn)
  rw [← mul_add,add_sub_cancel] at a
  exact a.enlarge h (le_of_eq (by ring))
end Touched

end

/-! ## Two perturbations around one smooth background and their weighted difference -/

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j k : ℕ}
variable {f g u v W x y z : Wiener.Field a b}

variable (h : Range L R δ)

include h in
theorem touched_zero (N : ℤ) (i : ℕ) (a₀ : 0 ≤ A) :
    Touched N L R δ i (0 : Wiener.Field a b) A :=
  ⟨a₀,(Graded.zero ..).enlarge (mul_nonneg a₀ (h.discount _))⟩

structure TripleTest (N : ℤ) (L R δ ρ : ℝ) (W : Wiener.Field a b)
    (i : ℕ) (x f g : Wiener.Field a b) (K : ℝ) : Prop where
  base : Cap N 4 x K
  left : Touched N L R δ i (f-x) (K*δ)
  right : Touched N L R δ i (g-x) (K*δ)
  change : Touched N L R δ i (W*(f-g)) (K*ρ)

include h
theorem same (p : Cap N 4 f K) (r : 0 ≤ ρ) (i : ℕ) : TripleTest N L R δ ρ W i f f f K := by
  refine ⟨p,?_,?_,?_⟩ <;> rw [sub_self]
  · exact touched_zero h _ _ (mul_nonneg p.nn h.nonnegative)
  · exact touched_zero h _ _ (mul_nonneg p.nn h.nonnegative)
  rw [mul_zero]
  exact touched_zero h _ _ (mul_nonneg p.nn r)

end

/-! ## Closure under linear operations, conjugation and changes of order -/

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j k : ℕ}
variable {f g u v W x y z : Wiener.Field a b}

variable (h : Range L R δ)

namespace TripleTest
variable (p : TripleTest N L R δ ρ W i x f g K)
include p

theorem conjugate (e : star W = W) : TripleTest N L R δ ρ W i (star x) (star f) (star g) K := by
  refine ⟨p.base.cap_star,?_,?_,?_⟩
  · rw [← star_sub]; exact p.left.conjugate
  · rw [← star_sub]; exact p.right.conjugate
  have t := p.change.conjugate
  rw [star_mul,e,star_sub,mul_comm] at t
  exact t

theorem add (q : TripleTest N L R δ ρ W i y u v A) :
    TripleTest N L R δ ρ W i (x+y) (f+u) (g+v) (K+A) := by
  refine ⟨p.base.add q.base,?_,?_,?_⟩
  · rw [add_mul,show f+u-(x+y)=f-x+(u-y) by abel]
    exact p.left.add q.left
  · rw [add_mul,show g+v-(x+y)=g-x+(v-y) by abel]
    exact p.right.add q.right
  rw [add_mul,show f+u-(g+v)=f-g+(u-v) by abel,mul_add]
  exact p.change.add q.change

theorem sub (q : TripleTest N L R δ ρ W i y u v A) :
    TripleTest N L R δ ρ W i (x-y) (f-u) (g-v) (K+A) := by
  refine ⟨p.base.sub q.base,?_,?_,?_⟩
  · rw [add_mul,sub_sub_sub_comm]
    exact p.left.sub q.left
  · rw [add_mul,sub_sub_sub_comm]
    exact p.right.sub q.right
  rw [add_mul,sub_sub_sub_comm,mul_sub W]
  exact p.change.sub q.change

include h
theorem move (j : ℕ) : TripleTest N L R δ ρ W (i+j) x f g K :=
  ⟨p.base,p.left.move h j,p.right.move h j,p.change.move h j⟩

theorem enlarge (d : K ≤ A) (s : 0 ≤ ρ) : TripleTest N L R δ ρ W i x f g A :=
  ⟨p.base.enlarge d,p.left.enlarge h (mul_le_mul_of_nonneg_right d h.nonnegative),
    p.right.enlarge h (mul_le_mul_of_nonneg_right d h.nonnegative),
    p.change.enlarge h (mul_le_mul_of_nonneg_right d s)⟩
end TripleTest

end

/-! ## A product rule retaining the small factor at the top order -/

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j k : ℕ}
variable {f g u v W x y z : Wiener.Field a b}

variable (h : Range L R δ)

namespace TripleTest
variable (p : TripleTest N L R δ ρ W i x f g K)
include p

include h
theorem product (q : TripleTest N L R δ ρ W j y u v A) :
    TripleTest N L R δ ρ W (i+j) (x*y) (f*u) (g*v) (34*K*A) := by
  have t := p.base.nn
  have a₀ := q.base.nn
  have b₀ := h.nonnegative
  have m {f u : Wiener.Field a b} (e : Touched N L R δ i (f-x) (K*δ))
      (d : Touched N L R δ j (u-y) (A*δ)) :
      Touched N L R δ (i+j) (f*u-x*y) (34*K*A*δ) := by
    have c := (d.smooth h p.base).move h i
    rw [Nat.add_comm j i] at c
    have z := (e.mixed h q.base d).add c
    rw [show f*u-x*y=(f-x)*u+(u-y)*x by ring]
    apply z.enlarge h
    linarith [mul_nonneg (mul_nonneg t a₀) b₀]
  refine ⟨(p.base.mul q.base).enlarge ?_,m p.left q.left,m p.right q.right,?_⟩
  · linarith [mul_nonneg t a₀]
  have d := q.change.mixed h p.base p.right
  rw [Nat.add_comm j i] at d
  have e := (p.change.mixed h q.base q.left).add d
  rw [show W*(f*u-g*v) = W*(f-g)*u+W*(u-v)*g by ring]
  exact e.enlarge h (le_of_eq (by ring))

theorem joint_change (u : i ≤ 3) :
    Joint N 1 R (W*(f-g)) (K*ρ*(L⁻¹+δ)) := by
  rcases Nat.eq_or_lt_of_le u with e|e
  · have t := p.change.bound.joint h.ratio.le u
    rwa [saving,if_pos e] at t
  have d := (p.change.plain h).subcritical h.ratio.le h.pos (by omega)
  rw [mul_comm (L⁻¹)] at d
  exact d.enlarge h.ratio.le (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right h.nonnegative) p.change.nn)
end TripleTest

end

end TraceSpace

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TraceSpace.Range.bounds
#print axioms MigrationGeometry.Carrier.TraceSpace.Touched.move
#print axioms MigrationGeometry.Carrier.TraceSpace.Touched.mixed
#print axioms MigrationGeometry.Carrier.TraceSpace.same
#print axioms MigrationGeometry.Carrier.TraceSpace.TripleTest.move
#print axioms MigrationGeometry.Carrier.TraceSpace.TripleTest.conjugate
#print axioms MigrationGeometry.Carrier.TraceSpace.TripleTest.product
#print axioms MigrationGeometry.Carrier.TraceSpace.TripleTest.joint_change
