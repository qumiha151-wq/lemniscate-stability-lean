import LengthGrowth.Barrier.Time

/-! The field, the linearization, and the scalar barrier. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Barrier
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
def twist (k g w : ℤ) := 2*((k*g+w*Q)*Q)
def along (k f : ℤ) := (Q^2-2*(k*f))*Q
def jerk (k a c : ℤ) := linear c - 3*(k^2*a)
def turn (k g a d w : ℤ) := 2*((a*g+k*d+w*Q)*Q)
def push (k f a c : ℤ) := (-2)*((a*f+k*c)*Q)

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

theorem twist_ok (x : Signal t K k) (u : Signal t G g) (v : Signal t W w) :
    Cube t (twist K G W) (k*g+w) := by
  have Q' := Q_mark t
  refine (((((x.mul u).add (v.mul Q')).mul Q').scalar 2).transfer rfl
    (by decide +kernel) rfl ?_)
  push_cast
  ring

theorem along_ok (x : Signal t K k) (u : Signal t F f) :
    Cube t (along K F) (1/2-k*f) := by
  have Q' := Q_mark t
  refine (((Q'.square.sub ((x.mul u).scalar 2)).mul Q').transfer rfl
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
    (u : Signal t A a) (v : Signal t D d) (b : Signal t W w) :
    Cube t (turn K G A D W) (g*a+k*d+w) := by
  have Q' := Q_mark t
  have h := ((u.mul y).add (x.mul v)).add (b.mul Q')
  refine (((h.mul Q').scalar 2).transfer rfl (by decide +kernel) rfl ?_)
  push_cast
  ring

theorem push_ok (x : Signal t K k) (y : Signal t F f)
    (u : Signal t A a) (v : Signal t C c) :
    Cube t (push K F A C) ((-f)*a-k*c) := by
  have h := (u.mul y).add (x.mul v)
  refine (((h.mul (Q_mark t)).scalar (-2)).transfer rfl (by decide +kernel) rfl ?_)
  push_cast
  ring

end Cube

end

section

open Real
set_option exponentiation.threshold 8192

def Pass (xs : List ℤ) (u : ℤ) : Prop :=
  Test (4*width) (2*grid^3) (2*((E*Q^2)*dif xs)-L*u)

instance (xs : List ℤ) (u : ℤ) : Decidable (Pass xs u) := by unfold Pass; infer_instance

theorem Pass.estimate {xs : List ℤ} {u : ℤ} {t v : ℝ} (h : Pass xs u)
    (a : Light xs) (b : Cube t u v) :
    |rise xs t - factor t * v| ≤ tol := by
  have w := (((((E_mark t).mul (Q_mark t).square).mul (a.slope t)).scalar 2).sub
    ((L_mark t).mul b))
  refine Test.bound h (by decide) (by decide) (by decide) ?_ w ?_
  · decide +kernel
  · push_cast
    ring

def sq4 {A : Type*} [Ring A] (u v w z : A) := u^2 + v^2 + w^2 + z^2

def cost (k f g : ℝ) := (1:ℝ)/3+1/9+((3/2-k^2)^2+f^2+g^2)/4

def reserve (k f g r S : ℝ) :=
  (cost k f g + 1/1000)*r + 1024*(3/10^8)^2*S + 4/10^24

def scale : ℤ := 9*10^24
def costWord (k f g : ℤ) :=
  (scale/3+scale/9+scale/1000)*(Q^2)^2+
    (scale/16)*(3*Q^2-2*k^2)^2+(scale/4)*((f^2+g^2)*Q^2)
def reserveWord (k f g r S : ℤ) :=
  costWord k f g*r + (1024*9*(scale/10^16))*(S*(Q^2*Q)) + 36*((Q^2)^2*Q)
def Check (xs : List ℤ) (u : ℤ) :=
  Test (6*width) (scale*grid^5)
    (scale*((E*(Q^2)^2)*dif xs)-L*u)

instance (xs : List ℤ) (u : ℤ) : Decidable (Check xs u) := by unfold Check; infer_instance

abbrev Four (t : ℝ) (u : ℤ) (x : ℝ) :=
  Mark high (phase t) (2*width) (256*grid^2) u ((grid:ℝ)^2*x)

theorem four_ok {t a b c d : ℝ} {A B C D : ℤ}
    (ha : Signal t A a) (hb : Signal t B b) (hc : Signal t C c) (hd : Signal t D d) :
    Four t (sq4 A B C D) (sq4 a b c d) := by
  refine (((ha.square.add hb.square).add hc.square).add hd.square).transfer
    rfl (by decide +kernel) rfl ?_
  unfold sq4
  ring

theorem check_ok {xs : List ℤ} {t k f g S J : ℝ} {K F G U V : ℤ}
    (ax : Light xs) (ak : Signal t K k) (af : Signal t F f) (ag : Signal t G g)
    (asq : Four t U S) (bsq : Four t V J)
    (h : Check xs (reserveWord K F G (val xs) (U+V))) :
    |rise xs t - factor t * reserve k f g (draw xs t) (S+J)| ≤ tol := by
  have q := Q_mark t
  have q₂ := q.square
  have q₄ := q₂.square
  have t₁ := q₄.scalar (scale/3+scale/9+scale/1000)
  have t₂ := (((q₂.scalar 3).sub (ak.square.scalar 2)).square).scalar (scale/16)
  have t₃ := (((af.square.add ag.square).mul q₂)).scalar (scale/4)
  have t₄ := (((asq.add bsq).mul (q₂.mul q))).scalar (1024*9*(scale/10^16))
  have t₅ := (q₄.mul q).scalar 36
  have i := (((((t₁.add t₂).add t₃).mul (ax.signal t)).add t₄).add t₅)
  have j := ((((E_mark t).mul q₄).mul (ax.slope t)).scalar scale).sub ((L_mark t).mul i)
  refine Test.bound h (by decide) (by decide) (by decide) ?_ j ?_
  · decide +kernel
  · unfold scale reserve cost
    norm_num
    ring

end

section

open Real
set_option exponentiation.threshold 8192

/-- Four lists and a constant fifth entry, all using the same dyadic grid. -/
structure Lines where
  k : List ℤ
  p : List ℤ
  f : List ℤ
  g : List ℤ
  w : ℤ

def first (l : List ℤ) := mix (fun i => 2*(-1:ℤ)^i) 0 l
def last (l : List ℤ) := mix (fun _ => (2:ℤ)) 0 l

def Bounded (y : Lines) := Light y.k ∧ Light y.p ∧ Light y.f ∧ Light y.g ∧
  |y.w| ≤ 8*grid
instance (y : Lines) : Decidable (Bounded y) := by unfold Bounded; infer_instance

def Principal (y : Lines) := Pass y.k (linear (val y.p)) ∧
    Pass y.p (bend (val y.k) (val y.f)) ∧
    Pass y.f (twist (val y.k) (val y.g) (y.w*E)) ∧
    Pass y.g (along (val y.k) (val y.f))
instance (y : Lines) : Decidable (Principal y) := by unfold Principal; infer_instance

def Response (y v : Lines) := Pass v.k (linear (val v.p)) ∧
    Pass v.p (jerk (val y.k) (val v.k) (val v.f)) ∧
    Pass v.f (turn (val y.k) (val y.g) (val v.k) (val v.g) (v.w*E)) ∧
    Pass v.g (push (val y.k) (val y.f) (val v.k) (val v.f))
instance (y v : Lines) : Decidable (Response y v) := by unfold Response; infer_instance

def power (v : Lines) := sq4 (val v.k) (val v.p) (val v.f) (val v.g)
def Budget (y v w : Lines) (r : List ℤ) := Check r
    (reserveWord (val y.k) (val y.f) (val y.g) (val r) (power v+power w))
instance (y v w : Lines) (r : List ℤ) : Decidable (Budget y v w r) := by
  unfold Budget; infer_instance

/-- All analytic estimates start from these finite tests. -/
structure Checked (y v w : Lines) (r : List ℤ) : Prop where
  core : Bounded y
  left : Bounded v
  right : Bounded w
  scalar : Light r
  state : Principal y
  a : Response y v
  b : Response y w
  bound : Budget y v w r

def squareSum (v : Lines) (t : ℝ) :=
  sq4 (draw v.k t) (draw v.p t) (draw v.f t) (draw v.g t)

theorem Bounded.energy {v : Lines} (h : Bounded v) (t : ℝ) :
    Four t (power v) (squareSum v t) :=
  four_ok (h.1.signal t) (h.2.1.signal t) (h.2.2.1.signal t) (h.2.2.2.1.signal t)

variable {y v w : Lines} {r : List ℤ} (h : Checked y v w r)

theorem Checked.rate (h : Checked y v w r) (t : ℝ) :
    |rise r t - factor t * reserve (draw y.k t) (draw y.f t) (draw y.g t) (draw r t)
       (squareSum v t+squareSum w t)| ≤ tol := by
  obtain ⟨a,_,c,d,_⟩ := h.core
  exact check_ok h.scalar (a.signal t) (c.signal t) (d.signal t)
    (h.left.energy t) (h.right.energy t) h.bound

theorem principal_estimate (b : Bounded y) (p : Principal y) (t : ℝ) :
    |rise y.k t - factor t * draw y.p t| ≤ tol ∧
    |rise y.p t - factor t * (draw y.f t - (draw y.k t)^3/2)| ≤ tol ∧
    |rise y.f t - factor t * (draw y.k t*draw y.g t + y.w/grid)| ≤ tol ∧
    |rise y.g t - factor t * (1/2-draw y.k t*draw y.f t)| ≤ tol := by
  obtain ⟨e₀,e₁,e₂,e₃⟩ := p
  obtain ⟨x,u,f,g,a⟩ := b
  exact ⟨e₀.estimate x (Cube.linear_ok (u.signal t)),
    e₁.estimate u (Cube.bend_ok (x.signal t) (f.signal t)),
    e₂.estimate f (Cube.twist_ok (x.signal t) (g.signal t) (constant_mark a t)),
    e₃.estimate g (Cube.along_ok (x.signal t) (f.signal t))⟩

theorem response_estimate (b : Bounded y) (c : Bounded v) (p : Response y v) (t : ℝ) :
    |rise v.k t - factor t * draw v.p t| ≤ tol ∧
    |rise v.p t - factor t * (draw v.f t - 3/2*(draw y.k t)^2*draw v.k t)| ≤ tol ∧
    |rise v.f t - factor t * (draw y.g t*draw v.k t + draw y.k t*draw v.g t + v.w/grid)| ≤ tol ∧
    |rise v.g t - factor t * ((-draw y.f t)*draw v.k t-draw y.k t*draw v.f t)| ≤ tol := by
  obtain ⟨e₀,e₁,e₂,e₃⟩ := p
  obtain ⟨x,h,f,g,a⟩ := c
  obtain ⟨k,_,z,l,_⟩ := b
  exact ⟨e₀.estimate x (Cube.linear_ok (h.signal t)),
    e₁.estimate h (Cube.jerk_ok (k.signal t) (x.signal t) (f.signal t)),
    e₂.estimate f (Cube.turn_ok (k.signal t) (l.signal t) (x.signal t) (g.signal t) (constant_mark a t)),
    e₃.estimate g (Cube.push_ok (k.signal t) (z.signal t) (x.signal t) (f.signal t))⟩

end

end LengthGrowth.Barrier
