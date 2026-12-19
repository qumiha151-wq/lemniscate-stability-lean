import LengthGrowth.Smoothing.UniformPairs

/-! # Frenet systems preserve convergence through every derivative -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LengthGrowth.Smoothing


def Family.scalar (u : Family) (i : ℕ) : PlaneField := fun t x => ↑(u.f t i x)

structure Frame where
  k : Family
  T : PlaneField
  norm : ∀ t x,‖T t x‖=1
  turn : ∀ t x,HasDerivAt (T t) ((k.f t 0 x:ℂ)*(Complex.I*T t x)) x

def dx (F : PlaneField) : PlaneField := fun t => deriv (F t)
def constant (z : ℂ) : PlaneField := fun _ _ => z

inductive Pair (p q : Frame) : PlaneField → PlaneField → Prop
  | coeff (i : ℕ) : Pair p q (p.k.scalar i) (q.k.scalar i)
  | tangent : Pair p q p.T q.T
  | fixed (z : ℂ) : Pair p q (constant z) (constant z)
  | sum {F G U V : PlaneField} (a : Pair p q F G) (b : Pair p q U V) :
      Pair p q (F+U) (G+V)
  | prod {F G U V : PlaneField} (a : Pair p q F G) (b : Pair p q U V) :
      Pair p q (F*U) (G*V)

namespace Pair
variable {p q : Frame} {F G : PlaneField}

theorem derivable (a : Pair p q F G) (t x : ℝ) :
    DifferentiableAt ℝ (F t) x ∧ DifferentiableAt ℝ (G t) x := by
  induction a with
  | coeff i =>
    exact ⟨(p.k.d t i x).ofReal_comp.differentiableAt,(q.k.d t i x).ofReal_comp.differentiableAt⟩
  | tangent => exact ⟨(p.turn t x).differentiableAt,(q.turn t x).differentiableAt⟩
  | fixed z => exact ⟨differentiableAt_const _,differentiableAt_const _⟩
  | sum _ _ ih jh => exact ⟨ih.1.add jh.1,ih.2.add jh.2⟩
  | prod _ _ ih jh => exact ⟨ih.1.mul jh.1,ih.2.mul jh.2⟩

theorem step (a : Pair p q F G) : Pair p q (dx F) (dx G) := by
  induction a with
  | coeff i =>
    have z (u : Family) : dx (u.scalar i)=u.scalar (i+1) :=
      funext fun t => funext fun x => (u.d t i x).ofReal_comp.deriv
    rw [z,z]
    exact coeff _
  | tangent =>
    have z (u : Frame) : dx u.T=u.k.scalar 0*(constant Complex.I*u.T) :=
      funext fun t => funext fun x => (u.turn t x).deriv
    rw [z,z]
    exact (coeff _).prod ((fixed _).prod tangent)
  | fixed z =>
    have y : dx (constant z)=constant 0 :=
      funext fun t => funext fun x => (hasDerivAt_const x z).deriv
    rw [y];exact fixed _
  | @sum f g u v a b ih jh =>
    have z : dx (f+u)=dx f+dx u := funext fun t => funext fun x =>
      ((a.derivable t x).1.hasDerivAt.add (b.derivable t x).1.hasDerivAt).deriv
    have y : dx (g+v)=dx g+dx v := funext fun t => funext fun x =>
      ((a.derivable t x).2.hasDerivAt.add (b.derivable t x).2.hasDerivAt).deriv
    rw [z,y]
    exact ih.sum jh
  | @prod f g u v a b ih jh =>
    have z : dx (f*u)=dx f*u+f*dx u := funext fun t => funext fun x =>
      ((a.derivable t x).1.hasDerivAt.mul (b.derivable t x).1.hasDerivAt).deriv
    have y : dx (g*v)=dx g*v+g*dx v := funext fun t => funext fun x =>
      ((a.derivable t x).2.hasDerivAt.mul (b.derivable t x).2.hasDerivAt).deriv
    rw [z,y]
    exact (ih.prod b).sum (a.prod jh)

theorem iterate (a : Pair p q F G) (m : ℕ) :
    Pair p q (fun t => iteratedDeriv m (F t)) (fun t => iteratedDeriv m (G t)) := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using a
  | succ m ih =>
    simp only [iteratedDeriv_succ]
    exact ih.step

end Pair

end LengthGrowth.Smoothing

#print axioms LengthGrowth.Smoothing.Pair.iterate
