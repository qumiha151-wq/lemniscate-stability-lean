import SolitonClassification.MomentDistance
import SolitonClassification.MomentPositive

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {ι α : Type*} [Fintype α] {R : ℚ} {S : Set (Poly ι)}
  {p : α → Poly ι} {a : α → ℝ}

def outside (p : α → Poly ι) (q : α → ℚ) (r : ℚ) :=
  (∑ i, (p i-C (q i))^2) - C r

/-- Every test is a comparison of the squared distance with a
rational number. The excluded open balls are specified by formal
identities in a rational polynomial ring. -/
def BallTests (R : ℚ) (S : Set (Poly ι)) (p : α → Poly ι) (a : α → ℝ) :=
  ∀ (q : α → ℚ) (r : ℚ), Cert R S (outside p q r) → (r:ℝ) ≤ energy a (center q)

theorem value_outside (x : ι → ℝ) (p : α → Poly ι) (q : α → ℚ) (r : ℚ) :
    value x (outside p q r) = energy (view p x) (center q)-(r:ℝ) := by
  simp only [outside,map_sub,map_sum,sq,value_mul,value_C,energy,view,center]

theorem BallTests.approx (h : BallTests R S p a) (hr : 0<R) (q : α → ℚ) :
    ∃ b∈observed R S p, energy b (center q)≤energy a (center q) := by
  have ne : (observed R S p).Nonempty := by
    by_contra d
    obtain ⟨n,g⟩ := exists_nat_gt (energy a (center q))
    have c : Cert R S (outside p q n) :=
      certificate hr fun x hx => False.elim (d ⟨_,x,hx,rfl⟩)
    exact g.not_ge (by simpa using h q n c)
  obtain ⟨b,hb,u⟩ := (observed_compact R S p).exists_isMinOn ne
    (show Continuous (fun z => energy z (center q)) by unfold energy;fun_prop).continuousOn
  refine ⟨b,hb,?_⟩
  by_contra! t
  obtain ⟨r,l,w⟩ := exists_rat_btwn t
  apply l.not_ge
  apply h
  apply certificate hr
  intro x hx
  rw [value_outside,sub_pos]
  exact w.trans_le (u (show view p x∈observed R S p from ⟨x,hx,rfl⟩))

/-- Elimination of all auxiliary variables, including the moment
variables. Both directions apply to arbitrary index sets of constraints. -/
theorem ball_tests_iff (hr : 0<R) :
    BallTests R S p a ↔ ∃ x, Feasible R S x ∧ ∀ i, value x (p i)=a i := by
  constructor
  · intro h
    obtain ⟨x,hx,g⟩ := nearby (observed_compact R S p) a (h.approx hr)
    exact ⟨x,hx,fun i => congrFun g i⟩
  · rintro ⟨x,hx,g⟩ q r c
    have t := c.sound hx
    rw [value_outside,show view p x=a from funext g] at t
    exact sub_nonneg.mp t

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.value_outside
#print axioms ClosedSimilarity.ShapeMoments.ball_tests_iff
