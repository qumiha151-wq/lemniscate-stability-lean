import Migration.Carrier.Wiener.PolynomialDefect

/-! # Uniform bounds for two values and the error after subtracting a directional derivative -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Wiener

section

open Modulation
variable {a b : ℝ} {j : ℕ} {N : ℤ} {ρ δ d A B : ℝ}

inductive Slot where
  | path : ℝ → Slot
  | left
  | right

abbrev Trial (a b : ℝ) := Slot → Pair a b

def Tangent (F : Trial a b) (V : Pair a b) :=
  ∀ i y, HasDerivAt (fun t => F (.path t) i y) (V i y) 0

structure Secant (N : ℤ) (j : ℕ) (ρ δ d : ℝ) (F : Trial a b) (A : ℝ) : Prop where
  base : Coupled N j ρ (F (.path 0)) A
  left : Coupled N j ρ (F .left - F (.path 0)) (A*δ)
  right : Coupled N j ρ (F .right - F (.path 0)) (A*δ)
  diff : Coupled N j ρ (F .left - F .right) (A*d)
  remainder : ∃ V, Tangent F V ∧ Coupled N j ρ (F .left - F .right - V) (A*δ*d)

variable {F G : Trial a b} {V W : Pair a b}

theorem Tangent.unique (h : Tangent F V) (g : Tangent F W) : V = W := by
  funext i y
  exact (h i y).unique (g i y)

theorem Tangent.mul (h : Tangent F V) (g : Tangent G W) :
    Tangent (F*G) (V * G (.path 0) + F (.path 0) * W) :=
  fun i y => (h i y).mul (g i y)

theorem Secant.bound (h : Secant N j ρ δ d F A) (g : Tangent F V) :
    Coupled N j ρ (F .left - F .right - V) (A*δ*d) := by
  obtain ⟨W,w,u⟩ := h.remainder
  rwa [g.unique w]

theorem Secant.const (h : Coupled N j ρ V A) (u : 0 ≤ δ) (w : 0 ≤ d)
    (n : 0 < N) (r : 0 ≤ ρ) : Secant N j ρ δ d (fun _ => V) A := by
  have ha := h.nn
  have z (x : ℝ) (p : 0 ≤ x) : Coupled N j ρ (0 : Pair a b) x :=
    (Coupled.zero N j ρ).enlarge n r p
  refine ⟨h,?_,?_,?_,0,fun i y => hasDerivAt_const _ _,?_⟩ <;>
    simp only [sub_self] <;> apply z <;> positivity

end

/-! ## Linear operations and conjugation keep the difference bound -/

section

open Modulation
variable {a b : ℝ} {j : ℕ} {N : ℤ} {ρ δ d A B : ℝ}

variable {F G : Trial a b} {V W : Pair a b}
namespace Secant
variable (h : Secant N j ρ δ d F A) (g : Secant N j ρ δ d G B)
include h

theorem weaken (n : 0 < N) (u : ρ ≤ 1) : Secant N j 1 δ d F A := by
  obtain ⟨V,v,r⟩ := h.remainder
  exact ⟨h.base.weaken n u,h.left.weaken n u,h.right.weaken n u,h.diff.weaken n u,
    V,v,r.weaken n u⟩

theorem conjugate : Secant N j ρ δ d (star F) A := by
  obtain ⟨V,v,r⟩ := h.remainder
  refine ⟨h.base.conjugate,?_,?_,?_,star V,?_,?_⟩
  · simpa [star_sub] using h.left.conjugate
  · simpa [star_sub] using h.right.conjugate
  · simpa [star_sub] using h.diff.conjugate
  · intro i y
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (v i y)
  simpa [star_sub] using r.conjugate

theorem neg : Secant N j ρ δ d (-F) A := by
  obtain ⟨V,v,r⟩ := h.remainder
  refine ⟨h.base.neg,?_,?_,?_, -V,fun i y => (v i y).neg,?_⟩
  · simpa only [Pi.neg_apply,neg_sub_neg,neg_sub] using h.left.neg
  · simpa only [Pi.neg_apply,neg_sub_neg,neg_sub] using h.right.neg
  · simpa only [Pi.neg_apply,neg_sub_neg,neg_sub] using h.diff.neg
  rw [show (-F) .left - (-F) .right - -V = -(F .left - F .right - V) by
    simp only [Pi.neg_apply]; abel]
  exact r.neg

include g

theorem add : Secant N j ρ δ d (F+G) (A+B) := by
  obtain ⟨V,v,r⟩ := h.remainder
  obtain ⟨W,w,s⟩ := g.remainder
  refine ⟨h.base.add g.base,?_,?_,?_,V+W,fun i y => (v i y).add (w i y),?_⟩
  · rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
    exact h.left.add g.left
  · rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
    exact h.right.add g.right
  · rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
    exact h.diff.add g.diff
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_sub_add_comm,add_mul,add_mul]
  exact r.add s

theorem sub : Secant N j ρ δ d (F-G) (A+B) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

end Secant

end

/-! ## No loss of the stronger estimate under multiplication by a weak term -/

section

open Modulation
variable {a b : ℝ} {j : ℕ} {N : ℤ} {ρ δ d A B : ℝ}

variable {F G : Trial a b} {V W : Pair a b}
namespace Secant
variable (h : Secant N j 1 δ d F A) (g : Secant N j ρ δ d G B)
  (n : 0 < N) (u : 0 ≤ ρ) (t : 0 ≤ δ) (s : δ ≤ 1) (w : 0 ≤ d)
include h g n u t s

theorem endpoint {i : Slot} (l : Weak N j (F i - F (.path 0)) (A*δ))
    (r : Coupled N j ρ (G i - G (.path 0)) (B*δ)) :
    Coupled N j ρ ((F*G) i - (F*G) (.path 0)) (8*A*B*δ) := by
  have ha := h.base.nn
  have hb := g.base.nn
  have y := (l.add h.base).raise n (show A*δ + A ≤ 2*A by
    linarith [mul_le_of_le_one_right ha s])
  rw [sub_add_cancel] at y
  have e := (y.product u r).add (l.product u g.base)
  rw [show (F*G) i - (F*G) (.path 0) =
    F i * (G i - G (.path 0)) + (F i - F (.path 0)) * G (.path 0) by
    simp only [Pi.mul_apply]; ring]
  exact e.enlarge n u (by linarith [show 0 ≤ A*B*δ by positivity])

include w

theorem product : Secant N j ρ δ d (F*G) (8*A*B) := by
  have ha := h.base.nn
  have hb := g.base.nn
  obtain ⟨V,v,r⟩ := h.remainder
  obtain ⟨W,z,q⟩ := g.remainder
  refine ⟨(h.base.product u g.base).enlarge n u (by linarith [mul_nonneg ha hb]),
    h.endpoint g n u t s h.left g.left,h.endpoint g n u t s h.right g.right,?_,_,
    v.mul z,?_⟩
  · have f := h.right.add h.base
    have l := g.left.add g.base
    rw [sub_add_cancel] at f l
    rw [show (F*G) .left - (F*G) .right =
      (F .left - F .right) * G .left + F .right * (G .left - G .right) by
        simp only [Pi.mul_apply]; ring]
    have i := (h.diff.product u l).add (f.product u g.diff)
    exact i.enlarge n u (by linarith [mul_le_of_le_one_right (show 0 ≤ A*B*d by positivity) s])
  have e := (((r.product u g.base).add (h.base.product u q)).add
    (h.diff.product u g.left)).add (h.right.product u g.diff)
  rw [show (F*G) .left - (F*G) .right - (V * G (.path 0) + F (.path 0) * W) =
    (F .left - F .right - V) * G (.path 0) + F (.path 0) * (G .left - G .right - W) +
      (F .left - F .right) * (G .left - G (.path 0)) +
      (F .right - F (.path 0)) * (G .left - G .right) by simp only [Pi.mul_apply]; ring]
  exact e.enlarge n u (by apply le_of_eq; ring)

end Secant

end

/-! ## Affine inputs have vanishing directional remainder -/

section

open Modulation
variable {a b : ℝ} {j : ℕ} {N : ℤ} {ρ δ d A B : ℝ}

variable {F : Trial a b}

theorem Secant.affine (n : 0 < N) (u : 0 ≤ ρ) (v : 0 ≤ δ) (w : 0 ≤ d)
    (p : Coupled N j ρ (F (.path 0)) A)
    (l : Coupled N j ρ (F .left - F (.path 0)) (A*δ))
    (r : Coupled N j ρ (F .right - F (.path 0)) (A*δ))
    (h : Coupled N j ρ (F .left - F .right) (A*d))
    (e : Tangent F (F .left - F .right)) : Secant N j ρ δ d F A := by
  refine ⟨p,l,r,h,_,e,?_⟩
  have z := p.nn
  rw [sub_self]
  exact (Coupled.zero N j _).enlarge n u (by positivity)

theorem Secant.enlarge (n : 0 < N) (u : 0 ≤ ρ) (v : 0 ≤ δ) (w : 0 ≤ d)
    (h : Secant N j ρ δ d F A) (p : A ≤ B) : Secant N j ρ δ d F B := by
  have g := mul_le_mul_of_nonneg_right p v
  obtain ⟨D,c,r⟩ := h.remainder
  exact ⟨h.base.enlarge n u p,h.left.enlarge n u g,h.right.enlarge n u g,
    h.diff.enlarge n u (mul_le_mul_of_nonneg_right p w),D,c,
    r.enlarge n u (mul_le_mul_of_nonneg_right g w)⟩

end

end Wiener

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Wiener.Tangent.unique
#print axioms MigrationGeometry.Carrier.Wiener.Secant.bound
#print axioms MigrationGeometry.Carrier.Wiener.Secant.const
#print axioms MigrationGeometry.Carrier.Wiener.Secant.conjugate
#print axioms MigrationGeometry.Carrier.Wiener.Secant.sub
#print axioms MigrationGeometry.Carrier.Wiener.Secant.product
#print axioms MigrationGeometry.Carrier.Wiener.Secant.affine
