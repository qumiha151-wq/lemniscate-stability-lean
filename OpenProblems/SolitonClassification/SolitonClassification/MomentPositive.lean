import SolitonClassification.MomentCut
import SolitonClassification.MomentSelection

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {R : ℚ} {S : Set (Poly ι)} {p : Poly ι}

theorem inconsistent_all (hr : 0<R) (h : -1∈coneOf R S) (p : Poly ι) :
    Cert R S p := by
  obtain ⟨A,e⟩ := has_size R p
  have t : Cert R S (-1) := h
  have f := (t.scale A (e.bound hr).1).add ((Cert.bound (S:=S) e).1)
  rwa [mul_neg_one,neg_add_cancel_left] at f

/-- The order-unit cone separates every polynomial lacking a finite
certificate, with a normalized functional over the rationals. -/
theorem separate (hr : 0<R) (h : ¬Cert R S p) :
    ∃ L : State ι, Positive R S L ∧ L 1=1 ∧ L p≤0 := by
  have w := certified R S
  have a : -1∉coneOf R S := fun g => h (inconsistent_all hr g p)
  have e : -1∉enlarge (coneOf R S) (-p) := by
    intro b
    have k := w.recover a b
    rw [neg_neg] at k
    exact h k
  obtain ⟨T,g,d,b,f⟩ := (w.extension _).total e
  have inc : ∀ q, Cert R S q → q∈T :=
    fun _ c => g (old_mem _ (show _∈coneOf R S from c))
  have t : Ordered T := by
    refine ⟨d,b,f,fun q => ?_⟩
    obtain ⟨A,v⟩ := has_size R q
    exact ⟨A,inc _ (Cert.bound v).1,inc _ (Cert.bound v).2⟩
  obtain ⟨L,one,l⟩ := t.functional
  have m := l _ (g (w.new_mem (-p)))
  rw [map_neg,neg_nonneg] at m
  refine ⟨L,⟨?_,?_⟩,one,m⟩
  · exact fun {v} hv q => l _ (inc _ (Cert.mask hv (.square q)))
  · exact fun {v} hv q hq => l _ (inc _ (Cert.mask hv (.test hq)))

/-- Strict positivity on a bounded system of arbitrary cardinality has
a finite algebraic proof involving just the given coordinate factors,
rational squares, and individual constraints. -/
theorem certificate (hr : 0<R) (h : ∀ x, Feasible R S x → 0<value x p) :
    Cert R S p := by
  by_contra n
  obtain ⟨L,d,e,v⟩ := separate hr n
  have l : (fun p => L p)∈base R S := ⟨L,fun _ => rfl,e,d⟩
  obtain ⟨x,hx,r⟩ := optimize hr ⟨_,l⟩ (-p)
  have q : L (-p)≤value x (-p) := r _ l
  rw [map_neg,map_neg,neg_le_neg_iff] at q
  exact (h x hx).not_ge (q.trans v)

theorem infeasible (hr : 0<R) :
    Cert R S (-1) ↔ ¬∃ x, Feasible R S x := by
  constructor
  · rintro c ⟨x,h⟩
    have k := c.sound h
    norm_num at k
  · exact fun d => certificate hr fun x h => False.elim (d ⟨x,h⟩)

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.separate
#print axioms ClosedSimilarity.ShapeMoments.certificate
#print axioms ClosedSimilarity.ShapeMoments.infeasible
