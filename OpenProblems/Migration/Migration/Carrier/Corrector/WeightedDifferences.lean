import Migration.Carrier.Damped.VariableInverse

/-! # Period-independent estimates with a weight on the difference only -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Corrector

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

structure Tested (N : ℤ) (j : ℕ) (W : Wiener.Field a b) (ρ : ℝ) (f g : Wiener.Field a b)
    (K : ℝ) : Prop where
  left : Cap N j f K
  right : Cap N j g K
  change : Cap N j (W*(f-g)) (K*ρ)

theorem tested_same (p : Cap N j f K) (h : 0 ≤ ρ) : Tested N j W ρ f f K := by
  refine ⟨p,p,?_⟩
  rw [sub_self,mul_zero]
  exact (Wiener.Bound.zero _ _ _).enlarge (mul_nonneg p.nn h)

namespace Tested
variable (p : Tested N j W ρ f g K)
include p

theorem enlarge (m : K ≤ A) (h : 0 ≤ ρ) : Tested N j W ρ f g A :=
  ⟨p.left.enlarge m,p.right.enlarge m,p.change.enlarge (mul_le_mul_of_nonneg_right m h)⟩

theorem conjugate (s : star W = W) : Tested N j W ρ (star f) (star g) K := by
  have t := p.change.cap_star
  rw [star_mul,s,star_sub,mul_comm] at t
  exact ⟨p.left.cap_star,p.right.cap_star,t⟩

theorem add (q : Tested N j W ρ u v A) : Tested N j W ρ (f+u) (g+v) (K+A) := by
  refine ⟨p.left.add q.left,p.right.add q.right,?_⟩
  rw [show f+u-(g+v) = (f-g)+(u-v) by abel,mul_add,add_mul]
  exact p.change.add q.change

theorem sub (q : Tested N j W ρ u v A) : Tested N j W ρ (f-u) (g-v) (K+A) := by
  refine ⟨p.left.sub q.left,p.right.sub q.right,?_⟩
  rw [sub_sub_sub_comm,mul_sub W,add_mul]
  exact p.change.sub q.change

theorem product (q : Tested N j W ρ u v A) : Tested N j W ρ (f*u) (g*v) (2*K*A) := by
  have e : K*A ≤ 2*K*A := by linarith [mul_nonneg p.left.nn q.left.nn]
  refine ⟨(p.left.mul q.left).enlarge e,(p.right.mul q.right).enlarge e,?_⟩
  rw [show W*(f*u-g*v) = W*(f-g)*u+g*(W*(u-v)) by ring]
  exact ((p.change.mul q.left).add (p.right.mul q.change)).enlarge (le_of_eq (by ring))

end Tested

end

/-! ## A single Lipschitz constant for any admissible algebraic expression -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

variable {X : Type} {U : Set (X → ℂ)} {m : Bool} {F : X → ℂ}
def probes (F : X → ℂ) (x : Cylinder a b → X) : Wiener.Field a b := fun p => F (x p)

def UniformTest (U : Set (X → ℂ)) (F : X → ℂ) (K : ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ {a b : ℝ} {W : Wiener.Field a b} {ρ : ℝ} {N : ℤ} {j : ℕ},
    star W = W → 0 ≤ ρ → ∀ x y : Cylinder a b → X,
    (∀ f ∈ U, Tested N j W ρ (probes f x) (probes f y) K) →
    Tested N j W ρ (probes F x) (probes F y) C

theorem rule_bound (p : Rule U U m F) (s : 0 ≤ K) : UniformTest U F K := by
  induction p with
  | constant z =>
    refine ⟨‖z‖,norm_nonneg _,?_⟩
    intro a b W ρ N j _ h x y _
    exact tested_same (Wiener.Bound.cap_const N j z) h
  | weak h => exact ⟨K,s,fun _ _ _ _ p => p _ h⟩
  | strong h => exact ⟨K,s,fun _ _ _ _ p => p _ h⟩
  | forget _ i => exact i
  | conjugate _ i =>
    obtain ⟨C,c,z⟩ := i
    exact ⟨C,c,fun w h x y p => (z w h x y p).conjugate w⟩
  | add _ _ i k =>
    obtain ⟨C,c,z⟩ := i
    obtain ⟨D,d,o⟩ := k
    exact ⟨C+D,by positivity,fun w h x y p => (z w h x y p).add (o w h x y p)⟩
  | sub _ _ i k =>
    obtain ⟨C,c,z⟩ := i
    obtain ⟨D,d,o⟩ := k
    exact ⟨C+D,by positivity,fun w h x y p => (z w h x y p).sub (o w h x y p)⟩
  | mul _ _ i k =>
    obtain ⟨C,c,z⟩ := i
    obtain ⟨D,d,o⟩ := k
    exact ⟨2*C*D,by positivity,fun w h x y p => (z w h x y p).product (o w h x y p)⟩

end

/-! ## The reciprocal estimate with a weight on the difference -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

theorem Tested.reciprocal (p : Tested N j W ρ f g K) (d : 0 ≤ ρ)
    (hf : Cap N j f⁻¹ B) (hg : Cap N j g⁻¹ B)
    (ef : f*f⁻¹ = 1) (eg : g*g⁻¹ = 1) : Tested N j W ρ f⁻¹ g⁻¹ (B+B*B*K) := by
  have a := hf.nn
  have b := p.left.nn
  have e : B ≤ B+B*B*K := le_add_of_nonneg_right (by positivity)
  refine ⟨hf.enlarge e,hg.enlarge e,?_⟩
  have w : W*(f⁻¹-g⁻¹) = -(f⁻¹*g⁻¹*(W*(f-g))) := by
    calc
      _ = W*(f⁻¹*(g*g⁻¹)-g⁻¹*(f*f⁻¹)) := by rw [ef,eg,mul_one,mul_one]
      _ = _ := by ring
  rw [w]
  exact ((hf.mul hg).mul p.change).neg.enlarge (by nlinarith [mul_nonneg a d])

theorem Tested.close (p : Tested N j W ρ f g K) (d : 0 ≤ ρ) (n : 0 < N)
    (h : Cap N j u⁻¹ B) (e : u*u⁻¹ = 1) (s : B*δ ≤ 1/2)
    (r : Cap N j (f-u) δ) (l : Cap N j (g-u) δ) :
    Tested N j W ρ f⁻¹ g⁻¹ (2*B+(2*B)*(2*B)*K) := by
  rw [mul_comm] at e
  obtain ⟨i,v⟩ := cap_perturb n h e r s
  obtain ⟨j,w⟩ := cap_perturb n h e l s
  exact p.reciprocal d i j v w

end

end Corrector

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Corrector.Tested.conjugate
#print axioms MigrationGeometry.Carrier.Corrector.Tested.product
#print axioms MigrationGeometry.Carrier.Corrector.rule_bound
#print axioms MigrationGeometry.Carrier.Corrector.Tested.close
