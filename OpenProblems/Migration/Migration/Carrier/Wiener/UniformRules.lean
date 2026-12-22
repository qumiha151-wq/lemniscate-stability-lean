import Migration.Carrier.Wiener.SecantAlgebra

/-! # Finite algebraic rules for estimates independent of the time slab and the long period -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Wiener

section

variable {X : Type*}

/-- Weak inputs permit a factor N in time mass. A strong monomial must contain
at least one strongly controlled factor. -/
inductive Rule (U V : Set (X → ℂ)) : Bool → (X → ℂ) → Prop
  | constant (z : ℂ) : Rule U V false (fun _ => z)
  | weak {f} (h : f ∈ U) : Rule U V false f
  | strong {f} (h : f ∈ V) : Rule U V true f
  | forget {f} (h : Rule U V true f) : Rule U V false f
  | conjugate {b f} (h : Rule U V b f) : Rule U V b (fun x => conj (f x))
  | add {b f g} (h : Rule U V b f) (k : Rule U V b g) : Rule U V b (fun x => f x + g x)
  | sub {b f g} (h : Rule U V b f) (k : Rule U V b g) : Rule U V b (fun x => f x - g x)
  | mul {b f g} (h : Rule U V false f) (k : Rule U V b g) : Rule U V b (fun x => f x * g x)

variable {U V : Set (X → ℂ)} {b : Bool} {f g : X → ℂ}
namespace Rule

theorem right (h : Rule U V b f) (k : Rule U V false g) : Rule U V b (fun x => f x * g x) := by
  simp_rw [mul_comm (f _) (g _)]
  exact k.mul h

theorem scalar (h : Rule U V b f) (z : ℂ) : Rule U V b (fun x => z * f x) :=
  (constant z).mul h

theorem real (h : Rule U V b f) : Rule U V b (fun x => ((f x).re : ℂ)) := by
  convert (h.add h.conjugate).scalar (1/2) using 1
  funext x
  apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]
  ring

theorem imag (h : Rule U V b f) : Rule U V b (fun x => ((f x).im : ℂ)) := by
  convert (h.sub h.conjugate).scalar (-Complex.I/2) using 1
  funext x
  apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]
  ring

theorem square (h : Rule U V true f) : Rule U V true (fun x => f x ^ 2) := by
  simp_rw [sq]
  exact h.forget.mul h

theorem cube (h : Rule U V true f) : Rule U V true (fun x => f x ^ 3) := by
  simp_rw [show (3:ℕ) = 2+1 by rfl,pow_succ]
  exact h.square.right h.forget

theorem pow (h : Rule U V false f) (n : ℕ) : Rule U V false (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using (constant (U:=U) (V:=V) 1)
  | succ n ih =>
    simp_rw [pow_succ]
    exact ih.mul h

end Rule

end

/-! ## A single uniform constant for all long periods, slabs and pairs of tested solutions -/

section

variable {X : Type*} {U V : Set (X → ℂ)} {m : Bool} {f g : X → ℂ}
  {A B : ℝ}

structure Window where
  a : ℝ
  b : ℝ
  N : ℤ
  j : ℕ
  δ : ℝ
  d : ℝ
  n : 0 < N
  small : 0 ≤ δ
  one : δ ≤ 1
  dist : 0 ≤ d

namespace Window
variable (s : Window)

def grade (m : Bool) : ℝ := if m then (s.N:ℝ)⁻¹ else 1

theorem nn (m : Bool) : 0 ≤ s.grade m := by
  have := s.n
  cases m <;> simp only [grade,Bool.false_eq_true,↓reduceIte] <;> positivity

abbrev Sample (X : Type*) := Slot → Bool → Cylinder s.a s.b → X

def pull (x : s.Sample X) (f : X → ℂ) : Trial s.a s.b :=
  fun t i y => f (x t i y)

def Controls (x : s.Sample X) (m : Bool) (f : X → ℂ) (A : ℝ) :=
  Secant s.N s.j (s.grade m) s.δ s.d (s.pull x f) A

def Inputs (x : s.Sample X) (U V : Set (X → ℂ)) (A : ℝ) :=
  (∀ f ∈ U, s.Controls x false f A) ∧ (∀ f ∈ V, s.Controls x true f A)

end Window

def UniformRule (U V : Set (X → ℂ)) (m : Bool) (f : X → ℂ) (A : ℝ) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : Window) (x : s.Sample X), s.Inputs x U V A → s.Controls x m f B

theorem Rule.estimate (u : Rule U V m f) (a : 0 ≤ A) : UniformRule U V m f A := by
  induction u with
  | constant z =>
    refine ⟨‖z‖,norm_nonneg _,?_⟩
    intro s x _
    exact Secant.const (Coupled.const s.n s.j z) s.small s.dist s.n zero_le_one
  | weak h => exact ⟨A,a,fun _ _ p => p.1 _ h⟩
  | strong h => exact ⟨A,a,fun _ _ p => p.2 _ h⟩
  | forget _ i =>
    obtain ⟨B,b,w⟩ := i
    exact ⟨B,b,fun s x p => (w s x p).weaken s.n (Coupled.step s.n)⟩
  | conjugate _ i =>
    obtain ⟨B,b,w⟩ := i
    exact ⟨B,b,fun s x p => (w s x p).conjugate⟩
  | add _ _ i k =>
    obtain ⟨B,b,w⟩ := i
    obtain ⟨C,c,r⟩ := k
    exact ⟨B+C,by positivity,fun s x p => (w s x p).add (r s x p)⟩
  | sub _ _ i k =>
    obtain ⟨B,b,w⟩ := i
    obtain ⟨C,c,r⟩ := k
    exact ⟨B+C,by positivity,fun s x p => (w s x p).sub (r s x p)⟩
  | mul _ _ i k =>
    obtain ⟨B,b,w⟩ := i
    obtain ⟨C,c,r⟩ := k
    exact ⟨8*B*C,by positivity,fun s x p => (w s x p).product (r s x p)
      s.n (s.nn _) s.small s.one s.dist⟩

end

end Wiener

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Wiener.Rule.real
#print axioms MigrationGeometry.Carrier.Wiener.Rule.imag
#print axioms MigrationGeometry.Carrier.Wiener.Rule.pow
#print axioms MigrationGeometry.Carrier.Wiener.Rule.estimate
