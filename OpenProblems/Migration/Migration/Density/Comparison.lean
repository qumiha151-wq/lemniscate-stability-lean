import Migration.Density.Chord
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Migration.Density.Riccati

/-! A two-extrema principle and weighted currents. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

namespace TwoExtrema

variable {p dp q dq : ℝ → ℝ} {P A B E : ℝ}

theorem top {f g : ℝ → ℝ} (per : Function.Periodic f P) (period : P≠0)
    (d : ∀ x, HasDerivAt f (g x) x) :
    ∃ t, g t = 0 ∧ ∀ x, f x ≤ f t := by
  have c := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  obtain ⟨_,⟨t,rfl⟩,mx⟩ := (per.compact_of_continuous period c).exists_isMaxOn
    (range_nonempty f) continuous_id.continuousOn
  have a : ∀ x, f x ≤ f t := fun x => mx (mem_range_self x)
  have m : IsLocalMax f t := Filter.Eventually.of_forall a
  exact ⟨t,m.hasDerivAt_eq_zero (d t),a⟩

theorem bottom {f g : ℝ → ℝ} (per : Function.Periodic f P) (period : P≠0)
    (d : ∀ x, HasDerivAt f (g x) x) :
    ∃ t, g t = 0 ∧ ∀ x, f t ≤ f x := by
  have c := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  obtain ⟨_,⟨t,rfl⟩,mx⟩ := (per.compact_of_continuous period c).exists_isMinOn
    (range_nonempty f) continuous_id.continuousOn
  have a : ∀ x, f t ≤ f x := fun x => mx (mem_range_self x)
  have m : IsLocalMin f t := Filter.Eventually.of_forall a
  exact ⟨t,m.hasDerivAt_eq_zero (d t),a⟩

/-- The same argument controls the solution and its derivative. The
constant is independent of the period and of the extremal locations. -/
theorem envelope (period : P≠0) (per : Function.Periodic p P)
    (peq : Function.Periodic q P)
    (d : ∀ x, HasDerivAt p (dp x) x) (d' : ∀ x, HasDerivAt q (dq x) x)
    (ha : 0≤A) (hb : 0≤B)
    (size : ∀ x, |p x| ≤ A*q x)
    (low : ∀ x, q x-E ≤ dp x)
    (high : ∀ x, |dq x| ≤ B*q x+E) :
    ∀ x, q x ≤ ((B+1)*A+1)*((B+2)*E) := by
  have bp : 0 ≤ B+1 := by positivity
  obtain ⟨u,hu,up⟩ := top
    (f := fun t => (B+1)*p t + q t)
    (g := fun t => (B+1)*dp t + dq t) (fun x => by simp only [per x,peq x]) period
    (fun x => ((d x).const_mul (B+1)).add (d' x))
  obtain ⟨v,hv,dn⟩ := bottom
    (f := fun t => (B+1)*p t - q t)
    (g := fun t => (B+1)*dp t - dq t) (fun x => by simp only [per x,peq x]) period
    (fun x => ((d x).const_mul (B+1)).sub (d' x))
  have qu : q u ≤ (B+2)*E := by
    linarith [mul_le_mul_of_nonneg_left (low u) bp,(abs_le.mp (high u)).1]
  have qv : q v ≤ (B+2)*E := by
    linarith [mul_le_mul_of_nonneg_left (low v) bp,(abs_le.mp (high v)).2]
  have pos : 0≤(B+1)*A+1 := by positivity
  intro x
  linarith [up x,dn x,
    mul_le_mul_of_nonneg_left (abs_le.mp (size u)).2 bp,
    mul_le_mul_of_nonneg_left (abs_le.mp (size v)).1 bp,
    mul_le_mul_of_nonneg_left qu pos,mul_le_mul_of_nonneg_left qv pos]
end TwoExtrema

end

section

/-- A general scalar equation with a weight adapted to its first
derivative coefficient. The function r measures their mismatch. -/
structure Oscillator where
  u : ℝ → ℂ
  v : ℝ → ℂ
  b : ℝ → ℝ
  W : ℝ → ℂ
  F : ℝ → ℂ
  w : ℝ → ℝ
  r : ℝ → ℝ
  pos : ∀ x, 0 < w x
  du : ∀ x, HasDerivAt u (v x) x
  dv : ∀ x, HasDerivAt v (F x + (b x:ℂ)*v x - W x*u x) x
  dw : ∀ x, HasDerivAt w ((r x-b x)*w x) x

namespace Oscillator

def proj (L : ℝ) (z : ℂ) : ℝ := z.re - L*z.im

theorem size_proj (L : ℝ) (z : ℂ) : |proj L z| ≤ (1+|L|)*‖z‖ := by
  unfold proj
  have h := abs_sub z.re (L*z.im)
  rw [abs_mul] at h
  rw [add_mul, one_mul]
  exact h.trans (add_le_add (Complex.abs_re_le_norm _)
    (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg L)))

theorem proj_d {f : ℝ → ℂ} {g : ℂ} {x : ℝ} (L : ℝ) (d : HasDerivAt f g x) :
    HasDerivAt (fun t => proj L (f t)) (proj L g) x :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x d).sub
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x d).const_mul L)

theorem star_d {f : ℝ → ℂ} {g : ℂ} {x : ℝ} (d : HasDerivAt f g x) :
    HasDerivAt (fun t => conj (f t)) (conj g) x :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x d

theorem square_d {f : ℝ → ℂ} {g : ℂ} {x : ℝ} (d : HasDerivAt f g x) :
    HasDerivAt (fun t => ‖f t‖^2) (2*(conj (f x)*g).re) x := by
  have a := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((star_d d).mul d)
  convert a using 1 <;> try rfl
  · funext y
    change ‖f y‖^2 = (conj (f y)*f y).re
    rw [Complex.conj_mul',←Complex.ofReal_pow,Complex.ofReal_re]
  · change _ = (conj g * f x+conj (f x)*g).re
    simp [Complex.mul_re]
    ring

variable (o : Oscillator)

def p (L x : ℝ) := 2*o.w x*proj L (conj (o.u x)*o.v x)

def q (x : ℝ) := o.w x * (‖o.u x‖^2+‖o.v x‖^2)

def dp (L x : ℝ) := 2*o.w x *
    (‖o.v x‖^2 + (L*(o.W x).im-(o.W x).re)*‖o.u x‖^2 +
     proj L (conj (o.u x)*o.F x) + o.r x*proj L (conj (o.u x)*o.v x))

def dq (x : ℝ) := o.w x * ((o.r x-o.b x)*‖o.u x‖^2 + (o.r x+o.b x)*‖o.v x‖^2 +
    2*(conj (o.v x)*(o.F x + (1-o.W x)*o.u x)).re)

end Oscillator

end

section

namespace Oscillator

variable (o : Oscillator)

theorem p_d (L x : ℝ) : HasDerivAt (o.p L) (o.dp L x) x := by
  have d := proj_d L ((star_d (o.du x)).mul (o.dv x))
  convert ((o.dw x).const_mul 2).mul d using 1 <;> try rfl
  have a : conj (o.v x) * o.v x +
        conj (o.u x)*(o.F x + (o.b x:ℂ)*o.v x - o.W x*o.u x) =
      (‖o.v x‖:ℂ)^2 + conj (o.u x)*o.F x + (o.b x:ℂ)*(conj (o.u x)*o.v x)
         - o.W x*(‖o.u x‖:ℂ)^2 := by
    rw [←Complex.conj_mul',←Complex.conj_mul']
    ring
  rw [a]
  simp [dp,proj,Complex.mul_re,Complex.mul_im,←Complex.ofReal_pow]
  ring

theorem q_d (x : ℝ) : HasDerivAt o.q (o.dq x) x := by
  convert (o.dw x).mul ((square_d (o.du x)).add (square_d (o.dv x))) using 1 <;> try rfl
  have a : conj (o.v x)*(o.F x + (o.b x:ℂ)*o.v x - o.W x*o.u x) =
      conj (o.v x)*(o.F x+(1-o.W x)*o.u x) - conj (o.v x)*o.u x +
      (o.b x:ℂ)*(‖o.v x‖:ℂ)^2 := by
    rw [←Complex.conj_mul']
    ring
  rw [a]
  simp [dq,Complex.mul_re,Complex.mul_im,←Complex.ofReal_pow]
  ring

theorem p_pe {P : ℝ} (L : ℝ) (pu : Function.Periodic o.u P)
    (pv : Function.Periodic o.v P) (pw : Function.Periodic o.w P) :
    Function.Periodic (o.p L) P := fun x => by simp only [p,pu x,pv x,pw x]

theorem q_pe {P : ℝ} (pu : Function.Periodic o.u P)
    (pv : Function.Periodic o.v P) (pw : Function.Periodic o.w P) :
    Function.Periodic o.q P := fun x => by simp only [q,pu x,pv x,pw x]

end Oscillator

end

end MigrationGeometry.Density
