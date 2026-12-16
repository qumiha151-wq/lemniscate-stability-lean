import SolitonClassification.MomentSelection

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {ι α : Type*} {R : ℚ} {S : Set (Poly ι)}

def loss (p : Poly ι) (a : ℝ) (f : Table ι) :=
  f (p*p) - 2*a*f p + a^2

theorem loss_bound {f : Table ι} (d : f ∈ base R S) (p : Poly ι) (a : ℝ) :
    (f p-a)^2 ≤ loss p a f := by
  obtain ⟨L,e,h,u⟩ := d
  unfold loss
  rw [e,e]
  linarith [u.variance h.le p]

theorem loss_nonneg {f : Table ι} (d : f ∈ base R S) (p : Poly ι) (a : ℝ) :
    0 ≤ loss p a f := (sq_nonneg _).trans (loss_bound d p a)

def fibre (R : ℚ) (S : Set (Poly ι)) (p : α → Poly ι) (a : α → ℝ) :=
  {f ∈ base R S | ∀ i, loss (p i) (a i) f = 0}

theorem fibre_face {p : α → Poly ι} {a : α → ℝ} (e : (fibre R S p a).Nonempty) :
    Face (base R S) (fibre R S p a) := by
  refine ⟨e,?_,fun x hx => hx.1,?_⟩
  · change IsClosed (base R S ∩ {f : Table ι | ∀ i, loss (p i) (a i) f=0})
    refine (base_closed R S).inter ?_
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro i
    exact isClosed_eq (by unfold loss; fun_prop) continuous_const
  · rintro f ⟨_,h⟩ y hy z hz b c hb hc one comb
    have both (i) : loss (p i) (a i) y=0 ∧ loss (p i) (a i) z=0 := by
      have m : b * loss (p i) (a i) y + c * loss (p i) (a i) z = 0 := by
        rw [←h i]
        unfold loss
        rw [comb,comb]
        linear_combination one * (a i)^2
      have l := mul_nonneg hb.le (loss_nonneg hy (p i) (a i))
      have r := mul_nonneg hc.le (loss_nonneg hz (p i) (a i))
      exact ⟨(mul_eq_zero.mp (le_antisymm (by linarith) l)).resolve_left hb.ne',
        (mul_eq_zero.mp (le_antisymm (by linarith) r)).resolve_left hc.ne'⟩
    exact ⟨⟨hy,fun i => (both i).1⟩,⟨hz,fun i => (both i).2⟩⟩

/-- Even infinitely many simultaneous zero-variance requirements are
exact. No support, rank or isolation assumption is needed. -/
theorem fibre_iff (hr : 0<R) (p : α → Poly ι) (a : α → ℝ) :
    (fibre R S p a).Nonempty ↔ ∃ x, Feasible R S x ∧ ∀ i, value x (p i) = a i := by
  constructor
  · intro e
    obtain ⟨f,hf,A⟩ := (fibre_face e).has_point (base_compact hr S)
    obtain ⟨L,g,u⟩ := point_pure hr A
    obtain ⟨x,hx,rfl⟩ := (pure_iff hr).mp u
    refine ⟨x,hx,fun i => ?_⟩
    rw [←g]
    have d := loss_bound hf.1 (p i) (a i)
    rw [hf.2 i] at d
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm d (sq_nonneg _)))
  · rintro ⟨x,hx,h⟩
    refine ⟨fun p => value x p,⟨value x,fun _ => rfl,value_one _,hx.positive⟩,fun i => ?_⟩
    change value x (p i*p i) - 2*a i*value x (p i) + (a i)^2 = 0
    rw [value_mul,h i]
    ring

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.loss_bound
#print axioms ClosedSimilarity.ShapeMoments.fibre_face
#print axioms ClosedSimilarity.ShapeMoments.fibre_iff
