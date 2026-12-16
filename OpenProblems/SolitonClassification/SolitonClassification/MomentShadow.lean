import SolitonClassification.MomentFibre

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {ι α : Type*} [Fintype α] {R : ℚ} {S : Set (Poly ι)}

/-- A finite list of coordinates, with just one additional coordinate for
the sum of the second moments. -/
def lift (p : α → Poly ι) (f : Table ι) : Option α → ℝ
  | none => ∑ i, f (p i*p i)
  | some i => f (p i)

def contact (a : α → ℝ) : Option α → ℝ
  | none => ∑ i, (a i)^2
  | some i => a i

def body (R : ℚ) (S : Set (Poly ι)) (p : α → Poly ι) :=
  lift p '' base R S

variable {p : α → Poly ι}

theorem lift_continuous (p : α → Poly ι) : Continuous (lift p) := by
  apply continuous_pi
  intro i
  cases i <;> simp only [lift] <;> fun_prop

theorem body_compact (hr : 0<R) (S : Set (Poly ι)) (p : α → Poly ι) :
    IsCompact (body R S p) := (base_compact hr S).image (lift_continuous p)

theorem body_bound {y : Option α → ℝ} (h : y ∈ body R S p) :
    ∑ i, (y (some i))^2 ≤ y none := by
  obtain ⟨f,d,rfl⟩ := h
  obtain ⟨L,g,one,pv⟩ := d
  simp only [lift,g]
  exact Finset.sum_le_sum fun i _ => pv.variance one.le _

theorem lift_contact {a : α → ℝ} {f : Table ι} (d : f ∈ base R S) :
    lift p f = contact a ↔ f ∈ fibre R S p a := by
  constructor
  · intro e
    have h (i : α) : f (p i)=a i := congrFun e (some i)
    have m : ∑ i, f (p i*p i) = ∑ i, (a i)^2 := congrFun e none
    have z : ∑ i, loss (p i) (a i) f = 0 := by
      simp only [loss,h,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      rw [m]
      have eq : ∑ i, 2*a i*a i = 2 * ∑ i, (a i)^2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [eq]
      ring
    exact ⟨d,fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      loss_nonneg d (p j) (a j))).mp z i (Finset.mem_univ i)⟩
  · intro k
    have eq (i : α) : f (p i) = a i := by
      have t := loss_bound d (p i) (a i)
      rw [k.2 i] at t
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm t (sq_nonneg _)))
    funext i
    cases i with
    | some j => exact eq j
    | none =>
      simp only [lift,contact]
      apply Finset.sum_congr rfl
      intro j _
      have l := k.2 j
      rw [loss,eq] at l
      linarith

/-- The exact contact criterion in one more dimension than the
selected data. The remaining variables are all projected out. -/
theorem contact_iff (hr : 0<R) (p : α → Poly ι) (a : α → ℝ) :
    contact a ∈ body R S p ↔ ∃ x, Feasible R S x ∧ ∀ i, value x (p i) = a i := by
  rw [←fibre_iff hr]
  constructor
  · rintro ⟨f,d,e⟩
    exact ⟨f,(lift_contact d).mp e⟩
  · rintro ⟨f,d⟩
    exact ⟨f,d.1,(lift_contact d.1).mpr d⟩

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.body_bound
#print axioms ClosedSimilarity.ShapeMoments.contact_iff
