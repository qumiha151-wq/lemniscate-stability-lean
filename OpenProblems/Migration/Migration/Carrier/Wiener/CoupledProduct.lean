import Migration.Carrier.Wiener.WienerScalars

/-! # Background and total field in a single product estimate -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Wiener

section

open Frequency Evolution LongPeriod CellFourier
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {A B C D : ℝ}

variable {f g : Field a b}

variable {ρ : ℝ}

/-- The first entry is the background and the second is the total field. -/
abbrev Pair (a b : ℝ) := Bool → Field a b

def diagonal (f : Field a b) : Pair a b := fun _ => f

def changeAt (P : Pair a b) : Field a b := P true - P false

structure Coupled (N : ℤ) (j : ℕ) (ρ : ℝ) (P : Pair a b) (A : ℝ) : Prop where
  base : Cap N j (P false) (ρ*A)
  total : Cap N j (P true) A
  change : Mass N j (changeAt P) ((N:ℝ)*ρ*A)

abbrev Weak (N : ℤ) (j : ℕ) := Coupled (a:=a) (b:=b) N j 1
abbrev Strong (N : ℤ) (j : ℕ) := Coupled (a:=a) (b:=b) N j (N:ℝ)⁻¹

namespace Coupled
variable {P Q : Pair a b}

theorem nn (h : Coupled N j ρ P A) : 0 ≤ A := h.total.nn

theorem add (h : Coupled N j ρ P A) (g : Coupled N j ρ Q B) : Coupled N j ρ (P+Q) (A+B) where
  base := by rw [mul_add]; exact h.base.add g.base
  total := h.total.add g.total
  change := by
    rw [mul_add,show changeAt (P+Q) = changeAt P + changeAt Q by
      simp only [changeAt,Pi.add_apply]; abel]
    exact h.change.add g.change

theorem neg (h : Coupled N j ρ P A) : Coupled N j ρ (-P) A where
  base := h.base.neg
  total := h.total.neg
  change := by
    rw [show changeAt (-P) = -changeAt P by simp only [changeAt,Pi.neg_apply]; abel]
    exact h.change.neg

theorem sub (h : Coupled N j ρ P A) (g : Coupled N j ρ Q B) : Coupled N j ρ (P-Q) (A+B) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem smul (h : Coupled N j ρ P A) (z : ℂ) : Coupled N j ρ (z • P) (‖z‖*A) where
  base := by rw [mul_left_comm]; exact h.base.smul z
  total := h.total.smul z
  change := by
    rw [mul_left_comm,show changeAt (z • P) = z • changeAt P by
      simp only [changeAt,Pi.smul_apply,smul_sub]]
    exact h.change.smul z

theorem conjugate (h : Coupled N j ρ P A) : Coupled N j ρ (star P) A where
  base := h.base.cap_star
  total := h.total.cap_star
  change := by
    rw [show changeAt (star P) = star (changeAt P) by simp [changeAt]]
    exact h.change.mass_star

theorem zero (N : ℤ) (j : ℕ) (ρ : ℝ) : Coupled N j ρ (0 : Pair a b) 0 where
  base := by rw [mul_zero]; exact Bound.zero N j _
  total := Bound.zero N j _
  change := by simp only [changeAt,Pi.zero_apply,sub_self,mul_zero]; exact Bound.zero N j _

end Coupled

end

/-! ## Exact cancellation of the factor N in a product difference -/

section

open Frequency Evolution LongPeriod CellFourier
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {A B C D : ℝ}

variable {f g : Field a b}

variable {ρ : ℝ}

variable {P Q : Pair a b}
namespace Coupled
variable (n : 0 < N)

theorem diag (h : Cap N j f A) (n : 0 < N) : Weak N j (diagonal f) A where
  base := by rw [one_mul]; exact h
  total := h
  change := by
    have t := h.nn
    rw [show changeAt (diagonal f) = 0 from sub_self f]
    exact (Bound.zero N j _).enlarge (by positivity)

include n

theorem enlarge (r : 0 ≤ ρ) (h : Coupled N j ρ P A) (u : A ≤ B) : Coupled N j ρ P B where
  base := h.base.enlarge (mul_le_mul_of_nonneg_left u r)
  total := h.total.enlarge u
  change := h.change.enlarge (mul_le_mul_of_nonneg_left u (by positivity))

theorem weaken (h : Coupled N j ρ P A) (r : ρ ≤ 1) : Weak N j P A where
  base := h.base.enlarge (mul_le_mul_of_nonneg_right r h.nn)
  total := h.total
  change := h.change.enlarge (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left r (by positivity)) h.nn)

theorem integrate (h : Strong N j P A) : Mass N j (changeAt P) A := by
  simpa only [mul_inv_cancel₀ (by positivity : (N:ℝ) ≠ 0),one_mul] using h.change

omit n in
theorem product (r : 0 ≤ ρ) (h : Weak N j P A) (u : Coupled N j ρ Q B) :
    Coupled N j ρ (P*Q) (2*A*B) := by
  have a := h.nn
  have b := u.nn
  refine ⟨(h.base.mul u.base).enlarge ?_,(h.total.mul u.total).enlarge ?_,?_⟩
  · linarith [show 0 ≤ ρ*A*B by positivity]
  · linarith [mul_nonneg a b]
  have d : changeAt (P*Q) = P true * changeAt Q + Q false * changeAt P := by
    simp only [changeAt,Pi.mul_apply]
    ring
  rw [d]
  exact ((h.total.localize u.change).add (u.base.localize h.change)).enlarge (by
    apply le_of_eq
    ring)

theorem strong_weak (h : Strong N j P A) : Weak N j P A :=
  h.weaken n (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N from n)))

omit n in
theorem mul (h : Weak N j P A) (u : Weak N j Q B) : Weak N j (P*Q) (2*A*B) :=
  h.product zero_le_one u

theorem act (h : Weak N j P A) (u : Strong N j Q B) : Strong N j (P*Q) (2*A*B) :=
  h.product (by positivity) u

end Coupled

end

/-! ## Elementary constructors for slow and localized components -/

section

open Frequency Evolution LongPeriod CellFourier
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {A B C D : ℝ}

variable {f g : Field a b}

variable {ρ : ℝ}

variable {P Q : Pair a b}
namespace Coupled
variable (n : 0 < N)

include n

theorem small (b : Cap N j (P false) ((N:ℝ)⁻¹*A)) (u : Cap N j (P true) A)
    (v : Mass N j (changeAt P) A) : Strong N j P A :=
  ⟨b,u,by rwa [mul_inv_cancel₀ (by positivity : (N:ℝ) ≠ 0),one_mul]⟩

theorem step : (N:ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N from n))

theorem small_diag (h : Cap N j f ((N:ℝ)⁻¹*A)) (v : 0 ≤ A) : Strong N j (diagonal f) A := by
  apply small n h (h.enlarge (mul_le_of_le_one_left v (step n)))
  rw [show changeAt (diagonal f) = 0 from sub_self f]
  exact (Bound.zero N j _).enlarge v

theorem grow (h : Strong N j P A) (u : A ≤ B) : Strong N j P B :=
  h.enlarge n (by positivity) u

theorem raise (h : Weak N j P A) (u : A ≤ B) : Weak N j P B :=
  h.enlarge n zero_le_one u

theorem const (j : ℕ) (z : ℂ) : Weak N j (fun _ _ => z : Pair a b) ‖z‖ :=
  diag (Bound.cap_const N j z) n

theorem one (j : ℕ) : Weak N j (1 : Pair a b) 1 :=
  diag (Bound.one N j) n

omit n in
theorem sum {ι : Type*} (s : Finset ι) {F : ι → Pair a b} {K : ι → ℝ}
    (h : ∀ i ∈ s, Coupled N j ρ (F i) (K i)) :
    Coupled N j ρ (∑ i ∈ s, F i) (∑ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (a:=a) (b:=b) N j ρ)
  | @insert i s z ih =>
    rw [Finset.sum_insert z,Finset.sum_insert z]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun k u => h k (Finset.mem_insert_of_mem u))

end Coupled

end

end Wiener

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Wiener.Coupled.add
#print axioms MigrationGeometry.Carrier.Wiener.Coupled.smul
#print axioms MigrationGeometry.Carrier.Wiener.Coupled.conjugate
#print axioms MigrationGeometry.Carrier.Wiener.Coupled.integrate
#print axioms MigrationGeometry.Carrier.Wiener.Coupled.product
#print axioms MigrationGeometry.Carrier.Wiener.Coupled.strong_weak
#print axioms MigrationGeometry.Carrier.Wiener.Coupled.act
#print axioms MigrationGeometry.Carrier.Wiener.Coupled.small_diag
#print axioms MigrationGeometry.Carrier.Wiener.Coupled.sum
