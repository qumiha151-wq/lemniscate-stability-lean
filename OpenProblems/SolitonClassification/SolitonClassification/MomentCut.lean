import SolitonClassification.MomentEnlarge

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {K : Set (Poly ι)} {p q : Poly ι}

/-- A total rational order, possibly identifying distinct polynomials. -/
structure Ordered (K : Set (Poly ι)) : Prop extends Wedge K where
  proper : -1∉K
  either : ∀ q, q∈K ∨ -q∈K
  bounded : ∀ p, ∃ c : ℚ, C c+p∈K ∧ C c-p∈K

def lowerSet (K : Set (Poly ι)) (p : Poly ι) : Set ℝ :=
  {x | ∃ r : ℚ, x=(r:ℝ) ∧ p-C r∈K}

def cut (K : Set (Poly ι)) (p : Poly ι) := sSup (lowerSet K p)

namespace Ordered
variable (w : Ordered K)
include w

theorem const_sign {c : ℚ} (h : C c∈K) : 0≤c := by
  by_contra! t
  have a := w.scale (-c⁻¹) (by exact neg_nonneg.mpr (inv_nonpos.mpr t.le)) h
  rw [←map_mul,neg_mul,inv_mul_cancel₀ t.ne,map_neg,map_one] at a
  exact w.proper a

theorem low (p : Poly ι) : (lowerSet K p).Nonempty := by
  obtain ⟨c,h,_⟩ := w.bounded p
  exact ⟨_, -c,rfl,by rwa [map_neg,sub_neg_eq_add,add_comm]⟩

theorem control {c : ℚ} (h : C c-p∈K) : ∀ r∈lowerSet K p, r≤(c:ℝ) := by
  rintro r ⟨a,rfl,b⟩
  have k := w.add h b
  rw [sub_add_sub_cancel,←map_sub] at k
  exact Rat.cast_le.mpr (sub_nonneg.mp (w.const_sign k))

theorem above {c : ℚ} (h : C c-p∈K) : cut K p≤(c:ℝ) :=
  csSup_le (w.low p) (w.control h)

theorem below {c : ℚ} (h : p-C c∈K) : (c:ℝ)≤cut K p := by
  obtain ⟨a,_,b⟩ := w.bounded p
  exact le_csSup (show BddAbove (lowerSet K p) from ⟨(a:ℝ),fun _ h => w.control b _ h⟩)
    ⟨c,rfl,h⟩

theorem of_lt {c : ℚ} (h : (c:ℝ)<cut K p) : p-C c∈K := by
  rcases w.either (C c-p) with g|g
  · exact False.elim (h.not_ge (w.above g))
  · rwa [neg_sub] at g

theorem of_gt {c : ℚ} (h : cut K p<(c:ℝ)) : C c-p∈K := by
  rcases w.either (p-C c) with g|g
  · exact False.elim (h.not_ge (w.below g))
  · rwa [neg_sub] at g

theorem fixed (r : ℚ) : cut K (C r)=(r:ℝ) :=
  le_antisymm (w.above (by rw [sub_self];exact w.zero)) (w.below (by rw [sub_self];exact w.zero))

theorem nonneg (h : p∈K) : 0≤cut K p := by
  simpa using w.below (c:=0) (p:=p) (by simpa)

theorem sum (p q : Poly ι) : cut K (p+q)=cut K p+cut K q := by
  apply le_antisymm
  · by_contra! t
    obtain ⟨r,a,b⟩ := exists_rat_btwn (show cut K p<cut K (p+q)-cut K q by linarith)
    obtain ⟨s,c,d⟩ := exists_rat_btwn (show cut K q<cut K (p+q)-r by linarith)
    have l : C (r+s)-(p+q)∈K := by
      rw [map_add,add_sub_add_comm]
      exact w.add (w.of_gt a) (w.of_gt c)
    have f := w.above l
    rw [Rat.cast_add] at f
    linarith
  · by_contra! t
    obtain ⟨r,a,b⟩ := exists_rat_btwn (show cut K (p+q)-cut K q<cut K p by linarith)
    obtain ⟨s,c,d⟩ := exists_rat_btwn (show cut K (p+q)-r<cut K q by linarith)
    have l : p+q-C (r+s)∈K := by
      rw [map_add,add_sub_add_comm]
      exact w.add (w.of_lt b) (w.of_lt d)
    have f := w.below l
    rw [Rat.cast_add] at f
    linarith

theorem functional : ∃ L : State ι, L 1=1 ∧ ∀ p∈K, 0≤L p := by
  let f : Poly ι →+ ℝ :=
    { toFun := cut K
      map_zero' := by simpa using w.fixed 0
      map_add' := w.sum }
  refine ⟨{f with map_smul' := map_rat_smul f},?_,fun _ h => w.nonneg h⟩
  change cut K 1=1
  simpa using w.fixed 1

end Ordered

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Ordered.sum
#print axioms ClosedSimilarity.ShapeMoments.Ordered.functional
