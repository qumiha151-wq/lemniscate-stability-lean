import CentroidEscape.Intrinsic.Scale

/-! The intrinsic system and all three response equations. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace CentroidEscape.Intrinsic
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real
set_option exponentiation.threshold 8192

/-- An integer numerator of degree three, scaled by twice the cube of the grid. -/
abbrev Cube (t : ℝ) (u : ℤ) (v : ℝ) :=
  Mark high (phase t) (3*width) (2^14*grid^3) u (2*(grid:ℝ)^3*v)

def linear (p : ℤ) := 2*(p*Q^2)
def bend (k f : ℤ) := linear f - k^2*k
def twist (k g : ℤ) := 2*((k*g)*Q)
def along (k f w : ℤ) := 2*((w*Q-k*f)*Q)
def jerk (k a c : ℤ) := linear c - 3*(k^2*a)
def turn (k g a d : ℤ) := 2*((a*g+k*d)*Q)
def push (k f a c w : ℤ) := 2*((w*Q-(a*f+k*c))*Q)

theorem Mark.transfer {B : ℤ} {z : ℂ} {n i : ℕ} {m u r w : ℤ} {v y : ℝ}
    (h : Mark B z n m u v) (hn : n = i) (hm : m ≤ r) (hw : u = w)
    (hy : v = y) : Mark B z i r w y := by
  subst i w y
  exact h.enlarge hm

namespace Cube
variable {t p k f g a c d w : ℝ} {P K F G A C D W : ℤ}

theorem linear_ok (u : Signal t P p) : Cube t (linear P) p := by
  refine (((u.mul (Q_mark t).square).scalar 2).transfer rfl (by decide +kernel) rfl ?_)
  push_cast
  ring

theorem bend_ok (x : Signal t K k) (u : Signal t F f) :
    Cube t (bend K F) (f-k^3/2) := by
  refine ((((u.mul (Q_mark t).square).scalar 2).sub (x.square.mul x)).transfer
    rfl (by decide +kernel) rfl ?_)
  push_cast
  ring

theorem twist_ok (x : Signal t K k) (u : Signal t G g) :
    Cube t (twist K G) (k*g) := by
  refine ((((x.mul u).mul (Q_mark t)).scalar 2).transfer rfl (by decide +kernel) rfl ?_)
  push_cast
  ring

theorem along_ok (x : Signal t K k) (u : Signal t F f) (v : Signal t W w) :
    Cube t (along K F W) (w-k*f) := by
  have Q' := Q_mark t
  refine (((((v.mul Q').sub (x.mul u)).mul Q').scalar 2).transfer rfl
    (by decide +kernel) rfl ?_)
  push_cast
  ring

theorem jerk_ok (x : Signal t K k) (u : Signal t A a) (v : Signal t C c) :
    Cube t (jerk K A C) (c-3/2*k^2*a) := by
  refine ((((v.mul (Q_mark t).square).scalar 2).sub ((x.square.mul u).scalar 3)).transfer
    rfl (by decide +kernel) rfl ?_)
  push_cast
  ring

theorem turn_ok (x : Signal t K k) (y : Signal t G g)
    (u : Signal t A a) (v : Signal t D d) :
    Cube t (turn K G A D) (g*a+k*d) := by
  have h := (u.mul y).add (x.mul v)
  refine (((h.mul (Q_mark t)).scalar 2).transfer rfl (by decide +kernel) rfl ?_)
  push_cast
  ring

theorem push_ok (x : Signal t K k) (y : Signal t F f)
    (u : Signal t A a) (v : Signal t C c) (b : Signal t W w) :
    Cube t (push K F A C W) (w-(f*a+k*c)) := by
  have h := (b.mul (Q_mark t)).sub ((u.mul y).add (x.mul v))
  refine (((h.mul (Q_mark t)).scalar 2).transfer rfl (by decide +kernel) rfl ?_)
  push_cast
  ring

end Cube

end

section

open Real
set_option exponentiation.threshold 8192

def Pass (xs : List ℤ) (u H : ℤ) : Prop :=
  Test (3*width) (16*grid^3) (16*(Q^2*dif xs)-15*u) H

instance (xs : List ℤ) (u H : ℤ) : Decidable (Pass xs u H) := by unfold Pass; infer_instance

theorem Pass.estimate {xs : List ℤ} {u H : ℤ} {t v : ℝ} (h : Pass xs u H)
    (hp : 0 < H) (a : Light xs) (b : Cube t u v) :
    |rise xs t - factor * v| ≤ tol H := by
  have w := ((((Q_mark t).square.mul (a.slope t)).scalar 16).sub (b.scalar 15))
  refine Test.bound h (by decide) hp (by decide) (by decide) ?_ w ?_
  · decide +kernel
  · unfold factor
    push_cast
    ring

end

section

open Real
set_option exponentiation.threshold 8192

/-- Four moving coordinates, an angle primitive and a constant speed. -/
structure Lines where
  k : List ℤ
  p : List ℤ
  f : List ℤ
  g : List ℤ
  h : List ℤ
  c : ℤ

def first (l : List ℤ) := mix (fun i => 2*(-1:ℤ)^i) 0 l
def last (l : List ℤ) := mix (fun _ => (2:ℤ)) 0 l

def Bounded (y : Lines) := Light y.k ∧ Light y.p ∧ Light y.f ∧ Light y.g ∧
  Light y.h ∧ |y.c| ≤ 10*grid
instance (y : Lines) : Decidable (Bounded y) := by unfold Bounded; infer_instance

def Principal (y : Lines) := Pass y.k (linear (val y.p)) (10^32) ∧
    Pass y.p (bend (val y.k) (val y.f)) (10^32) ∧
    Pass y.f (twist (val y.k) (val y.g)) (10^32) ∧
    Pass y.g (along (val y.k) (val y.f) (y.c*E)) (10^32) ∧
    Pass y.h (linear (val y.k)) (10^32)
instance (y : Lines) : Decidable (Principal y) := by unfold Principal; infer_instance

def Response (y v : Lines) := Pass v.k (linear (val v.p)) (10^16) ∧
    Pass v.p (jerk (val y.k) (val v.k) (val v.f)) (10^16) ∧
    Pass v.f (turn (val y.k) (val y.g) (val v.k) (val v.g)) (10^16) ∧
    Pass v.g (push (val y.k) (val y.f) (val v.k) (val v.f) (v.c*E)) (10^16) ∧
    Pass v.h (linear (val v.k)) (10^16)
instance (y v : Lines) : Decidable (Response y v) := by unfold Response; infer_instance

def centralTol : ℝ := 1/10^28
def columnTol : ℝ := 1/10^12
def constant (y : Lines) : ℝ := y.c/grid

variable {y v : Lines}

theorem principal_estimate (b : Bounded y) (p : Principal y) (t : ℝ) :
    |rise y.k t - factor * draw y.p t| ≤ centralTol ∧
    |rise y.p t - factor * (draw y.f t - (draw y.k t)^3/2)| ≤ centralTol ∧
    |rise y.f t - factor * (draw y.k t*draw y.g t)| ≤ centralTol ∧
    |rise y.g t - factor * (constant y-draw y.k t*draw y.f t)| ≤ centralTol ∧
    |rise y.h t - factor * draw y.k t| ≤ centralTol := by
  obtain ⟨e₀,e₁,e₂,e₃,e₄⟩ := p
  obtain ⟨x,u,f,g,h,a⟩ := b
  have d : (0 : ℤ) < 10^32 := by decide
  rw [show centralTol = tol (10^32) by norm_num [centralTol,tol]]
  exact ⟨e₀.estimate d x (Cube.linear_ok (u.signal t)),
    e₁.estimate d u (Cube.bend_ok (x.signal t) (f.signal t)),
    e₂.estimate d f (Cube.twist_ok (x.signal t) (g.signal t)),
    e₃.estimate d g (Cube.along_ok (x.signal t) (f.signal t) (constant_mark a t)),
    e₄.estimate d h (Cube.linear_ok (x.signal t))⟩

theorem response_estimate (b : Bounded y) (c : Bounded v) (p : Response y v) (t : ℝ) :
    |rise v.k t - factor * draw v.p t| ≤ columnTol ∧
    |rise v.p t - factor * (draw v.f t - 3/2*(draw y.k t)^2*draw v.k t)| ≤ columnTol ∧
    |rise v.f t - factor * (draw y.g t*draw v.k t + draw y.k t*draw v.g t)| ≤ columnTol ∧
    |rise v.g t - factor * (constant v-(draw y.f t*draw v.k t+draw y.k t*draw v.f t))| ≤ columnTol ∧
    |rise v.h t - factor * draw v.k t| ≤ columnTol := by
  obtain ⟨e₀,e₁,e₂,e₃,e₄⟩ := p
  obtain ⟨x,u,f,g,h,a⟩ := c
  obtain ⟨k,_,z,l,_⟩ := b
  have d : (0 : ℤ) < 10^16 := by decide
  rw [show columnTol = tol (10^16) by norm_num [columnTol,tol]]
  exact ⟨e₀.estimate d x (Cube.linear_ok (u.signal t)),
    e₁.estimate d u (Cube.jerk_ok (k.signal t) (x.signal t) (f.signal t)),
    e₂.estimate d f (Cube.turn_ok (k.signal t) (l.signal t) (x.signal t) (g.signal t)),
    e₃.estimate d g (Cube.push_ok (k.signal t) (z.signal t) (x.signal t) (f.signal t) (constant_mark a t)),
    e₄.estimate d h (Cube.linear_ok (x.signal t))⟩

end

end CentroidEscape.Intrinsic
