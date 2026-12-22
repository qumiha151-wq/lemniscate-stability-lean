import Migration.Carrier.Departure.SeriesResponse
import Migration.Carrier.Wiener.PolynomialEstimate

/-! # Quadratic vanishing and a Lipschitz estimate for the geometric polynomial -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section

open Frequency CellFourier Wiener
variable {j k l : ℕ} {A B C δ d : ℝ} {F G : Profile}

def Flat (j k : ℕ) (F : Profile) (A : ℝ) :=
  ∃ G : Profile, Budget j G A ∧ F = var^k * G

namespace Flat

theorem basic (h : Budget j F A) : Flat j 0 F A :=
  ⟨F,h,by rw [pow_zero,one_mul]⟩

theorem zero (j k : ℕ) : Flat j k 0 0 :=
  ⟨0,Budget.zero j,by rw [mul_zero]⟩

variable (h : Flat j k F A)
include h

theorem nn : 0 ≤ A := by
  obtain ⟨_,r,_⟩ := h
  exact r.nn

theorem weaken : Budget j F A := by
  obtain ⟨Q,b,rfl⟩ := h
  have u (n : ℕ) : Budget j (var^n) 1 := by
    induction n with
    | zero => simpa using Budget.unit j
    | succ n ih => simpa [pow_succ] using ih.mul (Budget.variable_bound j)
  simpa using (u k).mul b

theorem mono (l : A ≤ B) : Flat j k F B := by
  obtain ⟨Q,b,rfl⟩ := h
  exact ⟨Q,b.mono l,rfl⟩

theorem neg : Flat j k (-F) A := by
  obtain ⟨Q,b,rfl⟩ := h
  exact ⟨_,b.neg,by rw [mul_neg]⟩

theorem conjugate : Flat j k (star F) A := by
  obtain ⟨Q,b,rfl⟩ := h
  refine ⟨_,b.conjugate,?_⟩
  funext y
  change conj (var y ^ k * Q y) = var y ^ k * conj (Q y)
  rw [map_mul,map_pow,var,Complex.conj_ofReal]

theorem add (g : Flat j k G B) : Flat j k (F+G) (A+B) := by
  obtain ⟨U,u,rfl⟩ := h
  obtain ⟨V,v,rfl⟩ := g
  exact ⟨_,u.add v,by rw [mul_add]⟩

theorem mul (g : Flat j l G B) : Flat j (k+l) (F*G) (A*B) := by
  obtain ⟨U,u,rfl⟩ := h
  obtain ⟨V,v,rfl⟩ := g
  exact ⟨_,u.mul v,by rw [pow_add,mul_mul_mul_comm]⟩

theorem left (g : Budget j G B) : Flat j k (G*F) (B*A) := by
  simpa using (basic g).mul h

theorem right (g : Budget j G B) : Flat j k (F*G) (A*B) := h.mul (basic g)

theorem divide : Budget j ((var^k)⁻¹ * F) A := by
  obtain ⟨U,u,rfl⟩ := h
  have a : (var^k)⁻¹ * (var^k * U) = U := by
    funext y
    exact inv_mul_cancel_left₀ (pow_ne_zero k (var_ne y)) _
  rwa [a]

end Flat

end

/-! ## First differences and the quadratic remainder on amplitude series -/

section

open Frequency CellFourier Wiener
variable {j k l : ℕ} {A B C δ d : ℝ} {F G : Profile}

variable {P Q : Slot → Profile}

def Direction (P : Slot → Profile) (F : Profile) :=
  ∀ y, HasDerivAt (fun t => P (.path t) y) (F y) 0

structure Estimate (j : ℕ) (δ d : ℝ) (P : Slot → Profile) (A : ℝ) : Prop where
  base : Budget j (P (.path 0)) A
  left : Flat j 1 (P .left - P (.path 0)) (A*δ)
  right : Flat j 1 (P .right - P (.path 0)) (A*δ)
  diff : Flat j 1 (P .left - P .right) (A*d)
  remainder : ∃ V, Direction P V ∧ Flat j 2 (P .left - P .right - V) (A*δ*d)

theorem Direction.mul (h : Direction P F) (g : Direction Q G) :
    Direction (P*Q) (F*Q (.path 0)+P (.path 0)*G) :=
  fun y => (h y).mul (g y)

theorem Estimate.bound (h : Estimate j δ d P A) (g : Direction P F) :
    Flat j 2 (P .left - P .right - F) (A*δ*d) := by
  obtain ⟨V,v,u⟩ := h.remainder
  rwa [show F = V from funext fun y => (g y).unique (v y)]

theorem Estimate.affine (t : 0 ≤ δ) (w : 0 ≤ d) (z : Budget j (P (.path 0)) A)
    (l : Flat j 1 (P .left - P (.path 0)) (A*δ))
    (r : Flat j 1 (P .right - P (.path 0)) (A*δ))
    (q : Flat j 1 (P .left - P .right) (A*d)) (f : Direction P (P .left - P .right)) :
    Estimate j δ d P A := by
  refine ⟨z,l,r,q,_,f,?_⟩
  have := z.nn
  rw [sub_self]
  exact (Flat.zero j _).mono (by positivity)

theorem Estimate.const (t : 0 ≤ δ) (w : 0 ≤ d) (s : Budget j F A) :
    Estimate j δ d (fun _ => F) A := by
  have := s.nn
  apply Estimate.affine t w s <;> rw [sub_self]
  · exact (Flat.zero j _).mono (by positivity)
  · exact (Flat.zero j _).mono (by positivity)
  · exact (Flat.zero j _).mono (by positivity)
  exact fun y => hasDerivAt_const _ _

end

/-! ## The graded remainder is stable under conjugation and linear operations -/

section

open Frequency CellFourier Wiener
variable {j k l : ℕ} {A B C δ d : ℝ} {F G : Profile}

variable {P Q : Slot → Profile}

namespace Estimate
variable (h : Estimate j δ d P A) (g : Estimate j δ d Q B)
include h

theorem conjugate : Estimate j δ d (star P) A := by
  obtain ⟨V,v,r⟩ := h.remainder
  refine ⟨h.base.conjugate,?_,?_,?_,star V,?_,?_⟩
  · simpa [star_sub] using h.left.conjugate
  · simpa [star_sub] using h.right.conjugate
  · simpa [star_sub] using h.diff.conjugate
  · intro y
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (v y)
  simpa [star_sub] using r.conjugate

theorem neg : Estimate j δ d (-P) A := by
  obtain ⟨V,v,r⟩ := h.remainder
  refine ⟨h.base.neg,?_,?_,?_, -V,fun y => (v y).neg,?_⟩
  · simpa only [Pi.neg_apply,neg_sub_neg,neg_sub] using h.left.neg
  · simpa only [Pi.neg_apply,neg_sub_neg,neg_sub] using h.right.neg
  · simpa only [Pi.neg_apply,neg_sub_neg,neg_sub] using h.diff.neg
  rw [show (-P) .left - (-P) .right - -V = -(P .left - P .right - V) by
    simp only [Pi.neg_apply]; abel]
  exact r.neg

include g

theorem add : Estimate j δ d (P+Q) (A+B) := by
  obtain ⟨V,v,r⟩ := h.remainder
  obtain ⟨W,w,s⟩ := g.remainder
  refine ⟨h.base.add g.base,?_,?_,?_,V+W,fun y => (v y).add (w y),?_⟩
  · rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
    exact h.left.add g.left
  · rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
    exact h.right.add g.right
  · rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
    exact h.diff.add g.diff
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_sub_add_comm,add_mul,add_mul]
  exact r.add s

theorem sub : Estimate j δ d (P-Q) (A+B) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

end Estimate

end

/-! ## The product rule retains two amplitude powers in the nonlinear difference -/

section

open Frequency CellFourier Wiener
variable {j k l : ℕ} {A B C δ d : ℝ} {F G : Profile}

variable {P Q : Slot → Profile}

namespace Estimate
variable (h : Estimate j δ d P A) (g : Estimate j δ d Q B)
include h

variable (t : 0 ≤ δ) (s : δ ≤ 1) (w : 0 ≤ d)

theorem raise (v : 0 ≤ δ) (e : 0 ≤ d) (l : A ≤ C) : Estimate j δ d P C := by
  have b := mul_le_mul_of_nonneg_right l v
  obtain ⟨U,u,r⟩ := h.remainder
  exact ⟨h.base.mono l,h.left.mono b,h.right.mono b,h.diff.mono (mul_le_mul_of_nonneg_right l e),
    U,u,r.mono (mul_le_mul_of_nonneg_right b e)⟩

include g t s

theorem endpoint {i : Slot} (l : Flat j 1 (P i - P (.path 0)) (A*δ))
    (r : Flat j 1 (Q i - Q (.path 0)) (B*δ)) :
    Flat j 1 ((P*Q) i - (P*Q) (.path 0)) (4*A*B*δ) := by
  have ha := h.base.nn
  have hb := g.base.nn
  have y := (l.weaken.add h.base).mono (show A*δ + A ≤ 2*A by
    linarith [mul_le_of_le_one_right ha s])
  rw [sub_add_cancel] at y
  have e := (r.left y).add (l.right g.base)
  rw [show (P*Q) i - (P*Q) (.path 0) =
    P i * (Q i - Q (.path 0)) + (P i - P (.path 0)) * Q (.path 0) by
    simp only [Pi.mul_apply]; ring]
  exact e.mono (by linarith [show 0 ≤ A*B*δ by positivity])

include w

theorem product : Estimate j δ d (P*Q) (4*A*B) := by
  have ha := h.base.nn
  have hb := g.base.nn
  obtain ⟨V,v,r⟩ := h.remainder
  obtain ⟨W,z,q⟩ := g.remainder
  refine ⟨(h.base.mul g.base).mono (by linarith [mul_nonneg ha hb]),
    h.endpoint g t s h.left g.left,h.endpoint g t s h.right g.right,?_,_,v.mul z,?_⟩
  · have f := h.right.weaken.add h.base
    have l := g.left.weaken.add g.base
    rw [sub_add_cancel] at f l
    rw [show (P*Q) .left - (P*Q) .right =
      (P .left - P .right) * Q .left + P .right * (Q .left - Q .right) by
        simp only [Pi.mul_apply]; ring]
    exact ((h.diff.right l).add (g.diff.left f)).mono
      (by linarith [mul_le_of_le_one_right (show 0 ≤ A*B*d by positivity) s])
  have e := (((r.right g.base).add (q.left h.base)).add
    (h.diff.mul g.left)).add (h.right.mul g.diff)
  rw [show (P*Q) .left - (P*Q) .right - (V * Q (.path 0) + P (.path 0) * W) =
    (P .left - P .right - V) * Q (.path 0) + P (.path 0) * (Q .left - Q .right - W) +
      (P .left - P .right) * (Q .left - Q (.path 0)) +
      (P .right - P (.path 0)) * (Q .left - Q .right) by simp only [Pi.mul_apply]; ring]
  exact e.mono (by apply le_of_eq; ring)

end Estimate

end

/-! ## One estimate for every polynomial presentation of the normal law -/

section

open Frequency CellFourier Wiener
variable {j k l : ℕ} {A B C δ d : ℝ} {F G : Profile}

variable {P Q : Slot → Profile}

variable {I : Type} {U V : Set (I → ℂ)} {m : Bool} {f : I → ℂ}

def pull (p : Slot → Point → I) (f : I → ℂ) := fun s y => f (p s y)

def Inputs (j : ℕ) (δ d : ℝ) (p : Slot → Point → I) (U V : Set (I → ℂ)) (A : ℝ) :=
  (∀ f ∈ U, Estimate j δ d (pull p f) A) ∧ (∀ f ∈ V, Estimate j δ d (pull p f) A)

theorem uniform_estimate (h : Rule U V m f) (a : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {j δ d}, 0 ≤ δ → δ ≤ 1 → 0 ≤ d →
      ∀ (p : Slot → Point → I), Inputs j δ d p U V A → Estimate j δ d (pull p f) B := by
  induction h with
  | constant z =>
    exact ⟨‖z‖,norm_nonneg _,fun {_ _ _} t _ w _ _ =>
      Estimate.const t w (Budget.constant _ z)⟩
  | weak h => exact ⟨A,a,fun {_ _ _} _ _ _ _ p => p.1 _ h⟩
  | strong h => exact ⟨A,a,fun {_ _ _} _ _ _ _ p => p.2 _ h⟩
  | forget _ i => exact i
  | conjugate _ i =>
    obtain ⟨B,b,w⟩ := i
    exact ⟨B,b,fun {_ _ _} t s e q p => (w t s e q p).conjugate⟩
  | add _ _ i k =>
    obtain ⟨B,b,w⟩ := i
    obtain ⟨C,c,r⟩ := k
    exact ⟨B+C,by positivity,fun {_ _ _} t s e q p => (w t s e q p).add (r t s e q p)⟩
  | sub _ _ i k =>
    obtain ⟨B,b,w⟩ := i
    obtain ⟨C,c,r⟩ := k
    exact ⟨B+C,by positivity,fun {_ _ _} t s e q p => (w t s e q p).sub (r t s e q p)⟩
  | mul _ _ i k =>
    obtain ⟨B,b,w⟩ := i
    obtain ⟨C,c,r⟩ := k
    exact ⟨4*B*C,by positivity,fun {_ _ _} t s e q p => (w t s e q p).product (r t s e q p) t s e⟩

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.Flat.mul
#print axioms MigrationGeometry.Carrier.Departure.Flat.divide
#print axioms MigrationGeometry.Carrier.Departure.Estimate.affine
#print axioms MigrationGeometry.Carrier.Departure.Estimate.bound
#print axioms MigrationGeometry.Carrier.Departure.Estimate.conjugate
#print axioms MigrationGeometry.Carrier.Departure.Estimate.sub
#print axioms MigrationGeometry.Carrier.Departure.Estimate.product
#print axioms MigrationGeometry.Carrier.Departure.uniform_estimate
