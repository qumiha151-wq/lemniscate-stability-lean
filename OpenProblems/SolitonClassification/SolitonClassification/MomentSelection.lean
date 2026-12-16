import SolitonClassification.MomentBox
import SolitonClassification.MomentPeak
import SolitonClassification.MomentPure

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {R : ℚ} {S : Set (Poly ι)} {L P : State ι}

theorem Positive.normalize (h : Positive R S L) (e : 0<L 1) :
    (fun p => (L 1)⁻¹*L p) ∈ base R S := by
  refine ⟨(L 1)⁻¹ • L,fun p => ?_,?_,⟨?_,?_⟩⟩
  · rw [LinearMap.smul_apply,smul_eq_mul]
  · rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ e.ne']
  · intro m hm p
    exact mul_nonneg (inv_nonneg.mpr e.le) (h.square hm p)
  · intro m hm p hp
    exact mul_nonneg (inv_nonneg.mpr e.le) (h.tests hm p hp)

theorem point_pure (hr : 0<R) {f : Table ι} (pt : Face (base R S) {f}) :
    ∃ L : State ι, (∀ p, f p = L p) ∧ Pure R S L := by
  obtain ⟨L,g,h,m⟩ := pt.subset (mem_singleton f)
  refine ⟨L,g,m,h,?_⟩
  intro P hp hq
  rcases hp.mass_nonneg.eq_or_lt with z|p
  · intro t
    rw [hp.zero_of_mass_zero hr z.symm,z.symm,zero_mul]
  rcases hq.mass_nonneg.eq_or_lt with z|q
  · intro t
    have a := hq.zero_of_mass_zero hr z.symm t
    rw [LinearMap.sub_apply] at a z
    rw [←sub_eq_zero.mp a,←sub_eq_zero.mp z.symm,h,one_mul]
  have sum : P 1 + (L-P) 1=1 := by rw [LinearMap.sub_apply,add_sub_cancel,h]
  have all (t : Poly ι) :
      f t=P 1*((P 1)⁻¹*P t)+(L-P) 1*(((L-P) 1)⁻¹*(L-P) t) := by
    rw [g,mul_inv_cancel_left₀ p.ne',mul_inv_cancel_left₀ q.ne',
      LinearMap.sub_apply,add_sub_cancel]
  obtain ⟨d,_⟩ := pt.split f (mem_singleton f)
    _ (hp.normalize p) _ (hq.normalize q) _ _ p q sum all
  change (fun t => (P 1)⁻¹*P t) = f at d
  intro t
  have eq : (P 1)⁻¹*P t=f t := congrFun d t
  rw [←g,←eq,mul_inv_cancel_left₀ p.ne']

theorem Face.has_point {α : Type*} {K T : Set (α → ℝ)}
    (f : Face K T) (k : IsCompact K) : ∃ x∈T, Face K {x} := by
  obtain ⟨x,h⟩ := Face.point (k.of_isClosed_subset f.closed f.subset) f.nonempty
  refine ⟨x,h.subset (mem_singleton x),h.nonempty,h.closed,h.subset.trans f.subset,?_⟩
  intro w hw y hy z hz a b ha hb one sum
  obtain ⟨u,v⟩ := f.split w (h.subset hw) y hy z hz a b ha hb one sum
  exact h.split w hw y u z v a b ha hb one sum

/-- Any linear objective on the moment set attains its maximum on
an actual solution of the polynomial constraints. -/
theorem optimize (hr : 0<R) (w : (base R S).Nonempty) (p : Poly ι) :
    ∃ x, Feasible R S x ∧ ∀ f∈base R S, f p ≤ value x p := by
  have k := base_compact hr S
  obtain ⟨u,F,h⟩ := (Face.full k w).maximum k p
  obtain ⟨f,hf,A⟩ := F.has_point k
  obtain ⟨L,g,a⟩ := point_pure hr A
  obtain ⟨x,e,rfl⟩ := (pure_iff hr).mp a
  exact ⟨x,e,fun y hy => (h y hy).trans_eq (hf.2.symm.trans (g p))⟩

theorem existence (hr : 0<R) :
    (base R S).Nonempty ↔ ∃ x, Feasible R S x := by
  constructor
  · intro non
    obtain ⟨x,e,_⟩ := optimize hr non 0
    exact ⟨x,e⟩
  · rintro ⟨x,h⟩
    exact ⟨_,value x,fun _ => rfl,value_one _,h.positive⟩

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.point_pure
#print axioms ClosedSimilarity.ShapeMoments.optimize
#print axioms ClosedSimilarity.ShapeMoments.existence
