import Migration.Carrier.Wiener.UniformRules

/-! # A uniform Lipschitz estimate for the nonlinear part of the normalized polynomial -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Wiener

section

variable {X : Type*} {U V : Set (X → ℂ)} {m : Bool} {f g : X → ℂ}
  {A B : ℝ}

open Modulation
namespace Polynomial
variable {z a b c : X → ℂ} {x t : X → ℝ} {p : X → Fields}

theorem h_rule (w : Rule U V false z) : Rule U V false (fun i => (square (z i):ℂ)) := by
  simp_rw [square_eq]
  exact w.mul w.conjugate

theorem q_rule (w : Rule U V false z) (d : Rule U V true a) :
    Rule U V true (fun i => one (z i) (a i)) := w.conjugate.mul d

theorem d_rule (w : Rule U V false z) (d : Rule U V true a) (e : Rule U V true b) :
    Rule U V true (fun i => two (z i) (a i) (b i)) :=
  ((h_rule w).mul (q_rule w e)).sub (q_rule w d).square

theorem e_rule (w : Rule U V false z) (d : Rule U V true a) (e : Rule U V true b)
    (r : Rule U V true c) : Rule U V true (fun i => three (z i) (a i) (b i) (c i)) :=
  ((((h_rule w).pow 2).mul (q_rule w r)).sub
    ((((h_rule w).scalar 3).mul (q_rule w d)).right (q_rule w e).forget)).add
      ((q_rule w d).cube.scalar 2)

theorem cubic_rule (h : Rule U V false (fun i => (k (x i):ℂ)))
    (j : Rule U V false (fun i => (t i:ℂ)))
    (u : Rule U V true a) (v : Rule U V true b) (l : Rule U V true c) :
    Rule U V true (fun i => (cubic (x i) (t i) (a i) (b i) (c i):ℂ)) := by
  have m := (j.mul h).add u.imag.forget
  have y := (((l.imag.sub ((u.real.scalar 3).right v.imag.forget)).sub
    (v.real.right m)).add ((u.real.square.scalar 2).right m)).add
    (((j.scalar (3*2⁻¹)).mul h).mul u.imag.square)
  simp only [cubic,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_pow,Complex.ofReal_ofNat,div_eq_mul_inv]
  exact y.add (u.imag.cube.right (.constant 2⁻¹))

end Polynomial

end

/-! ## The entire polynomial has the better of the two estimates, including the velocity term -/

section

variable {X : Type*} {U V : Set (X → ℂ)} {m : Bool} {f g : X → ℂ}
  {A B : ℝ}

open Modulation
namespace Polynomial
variable {z a b c : X → ℂ} {x t : X → ℝ} {p : X → Fields}

theorem clear_rule (h : Rule U V false (fun i => (k (x i):ℂ)))
    (d : Rule U V false (fun i => T (x i)))
    (w : Rule U V false (fun i => (p i).1))
    (r : Rule U V true (fun i => (p i).2.1))
    (l : Rule U V true (fun i => (p i).2.2.1))
    (m : Rule U V true (fun i => (p i).2.2.2.1))
    (v : Rule U V true (fun i => (p i).2.2.2.2)) :
    Rule U V true (fun i => (clear (x i) (p i):ℂ)) := by
  have y := h_rule w
  have u := q_rule w r
  have j := (y.pow 3).mul ((w.mul (w.conjugate.pow 2)).mul v)
  have g := ((y.pow 2).scalar ((3*stress:ℝ):ℂ)).mul u.conjugate
  have e := cubic_rule h y u (d_rule w r l) (e_rule w r l m)
  simp only [clear,Complex.ofReal_add]
  exact (d.conjugate.mul (j.sub g)).imag.add e

theorem factor_rule (r : Rule U V false z) (l : Rule U V false (fun i => (z i)⁻¹))
    (u : Rule U V false a) : Rule U V false (fun i => (factor (z i) (a i):ℂ)) := by
  simp only [factor,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_ofNat]
  exact (Rule.constant 1).sub ((((u.sub r).mul l).real).scalar 9)

theorem test_rule (e : Rule U V false z) (b : Rule U V false (fun i => (z i)⁻¹))
    (g : Rule U V false (fun i => (scale (z i) (t i):ℂ)))
    (h : Rule U V false (fun i => (k (x i):ℂ))) (d : Rule U V false (fun i => T (x i)))
    (w : Rule U V false (fun i => (p i).1))
    (r : Rule U V true (fun i => (p i).2.1))
    (l : Rule U V true (fun i => (p i).2.2.1))
    (m : Rule U V true (fun i => (p i).2.2.2.1))
    (v : Rule U V true (fun i => (p i).2.2.2.2)) :
    Rule U V true (fun i => (test (x i) (z i) (t i) (p i):ℂ)) := by
  simp only [test,Complex.ofReal_mul]
  exact (g.mul (factor_rule e b w)).mul (clear_rule h d w r l m v)

end Polynomial

end

/-! ## Uniform control requires six weak and four strong inputs -/

section

open Modulation
namespace Polynomial
variable {A B : ℝ}

structure Data where
  x : ℝ
  z : ℂ
  r : ℝ
  p : Fields

def output (u : Data) : ℂ := test u.x u.z u.r u.p

def low : Set (Data → ℂ) :=
  {Data.z,fun u => u.z⁻¹,fun u => (scale u.z u.r:ℂ),fun u => (k u.x:ℂ),fun u => T u.x,
    fun u => u.p.1}

def high : Set (Data → ℂ) :=
  {fun u => u.p.2.1,fun u => u.p.2.2.1,fun u => u.p.2.2.2.1,fun u => u.p.2.2.2.2}

theorem rule : Rule low high true output := by
  apply test_rule (x:=Data.x) (z:=Data.z) (t:=Data.r) (p:=Data.p)
  all_goals first | apply Rule.weak | apply Rule.strong
  all_goals simp [low,high]

structure Ready (s : Window) (u : s.Sample Data) (A : ℝ) : Prop where
  speed : s.Controls u false Data.z A
  inverse : s.Controls u false (fun y => y.z⁻¹) A
  scale : s.Controls u false (fun y => (Polynomial.scale y.z y.r:ℂ)) A
  curvature : s.Controls u false (fun y => (k y.x:ℂ)) A
  tangent : s.Controls u false (fun y => T y.x) A
  frame : s.Controls u false (fun y => y.p.1) A
  first : s.Controls u true (fun y => y.p.2.1) A
  second : s.Controls u true (fun y => y.p.2.2.1) A
  third : s.Controls u true (fun y => y.p.2.2.2.1) A
  velocity : s.Controls u true (fun y => y.p.2.2.2.2) A

theorem Ready.inputs {s : Window} {u : s.Sample Data} (h : Ready s u A) :
    s.Inputs u low high A := by
  constructor
  · intro f hf
    simp only [low,mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.speed
    · exact h.inverse
    · exact h.scale
    · exact h.curvature
    · exact h.tangent
    exact h.frame
  intro f hf
  simp only [high,mem_insert_iff,mem_singleton_iff] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact h.first
  · exact h.second
  · exact h.third
  exact h.velocity

theorem secant_bound (h : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : Window) (u : s.Sample Data), Ready s u A →
      ∀ V, Tangent (s.pull u output) V →
      Strong s.N s.j (s.pull u output .left - s.pull u output .right - V) (B*s.δ*s.d) := by
  obtain ⟨B,b,g⟩ := rule.estimate h
  exact ⟨B,b,fun s u p _ v => Secant.bound (g s u p.inputs) v⟩

end Polynomial

end

end Wiener

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Wiener.Polynomial.cubic_rule
#print axioms MigrationGeometry.Carrier.Wiener.Polynomial.e_rule
#print axioms MigrationGeometry.Carrier.Wiener.Polynomial.clear_rule
#print axioms MigrationGeometry.Carrier.Wiener.Polynomial.test_rule
#print axioms MigrationGeometry.Carrier.Wiener.Polynomial.rule
#print axioms MigrationGeometry.Carrier.Wiener.Polynomial.secant_bound
