import Migration.Density.Transport
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Migration.Density.Recovery
import Migration.Density.High

/-! Uniform separation from resonance and one-period comparison. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

namespace Damped
open Real

variable {z a : ℂ} {μ : ℝ}

theorem speed (hz : z.re=1/2) (m : μ^2=1+|z.im|)
    (ha : a^2=-(z+1)) (pa : 0≤a.re) :
    μ ≤ 6*a.re+2 ∧ μ ≤ 2*‖a‖ := by
  have im : |z.im|=2*a.re*|a.im| := by
    have h := congrArg Complex.im ha
    rw [pow_two,Complex.mul_im,Complex.neg_im,Complex.add_im,Complex.one_im] at h
    rw [show z.im=-(2*a.re*a.im) by linarith,abs_neg,abs_mul,abs_of_nonneg (by positivity)]
  have re : a.im^2=3/2+a.re^2 := by
    have h := congrArg Complex.re ha
    rw [pow_two,Complex.mul_re,Complex.neg_re,Complex.add_re,Complex.one_re] at h
    nlinarith
  have t : ‖a‖^2=a.re^2+a.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  have n : 2*a.re*|a.im|≤a.re^2+a.im^2 := by
    nlinarith [sq_nonneg (a.re-|a.im|),sq_abs a.im]
  constructor <;> nlinarith [norm_nonneg a, sq_nonneg a.re]

theorem arc (hz : z.re=1/2) (ha : a^2=-(z+1)) (pa : 0≤a.re) (ua : a.re≤1/4) :
    cos ((-a*((2*π:ℝ):ℂ)).im) ≤ 1/2 := by
  have re : a.im^2=3/2+a.re^2 := by
    have h := congrArg Complex.re ha
    rw [pow_two,Complex.mul_re,Complex.neg_re,Complex.add_re,Complex.one_re] at h
    nlinarith
  have l : 7/6 ≤ |a.im| := by nlinarith [sq_nonneg a.re,sq_abs a.im,abs_nonneg a.im]
  have u : |a.im| ≤ 3/2 := by nlinarith [sq_abs a.im,abs_nonneg a.im]
  have c : cos (|a.im| *(2*π)-2*π) ≤ cos (π/3) := by
    apply cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · linarith [mul_le_mul_of_nonneg_right u pi_pos.le]
    · linarith [mul_le_mul_of_nonneg_right l pi_pos.le]
  rw [cos_sub_two_pi,cos_pi_div_three] at c
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,Complex.neg_im,
    ←cos_abs,abs_mul,abs_neg,abs_of_pos (by positivity : 0<2*π)]
  exact c

theorem gap (hz : z.re=1/2) (ha : a^2=-(z+1)) (pa : 0≤a.re) :
    1/2 ≤ ‖Complex.exp (-a*((2*π:ℝ):ℂ))-1‖ := by
  have lt : (Complex.exp (-a*((2*π:ℝ):ℂ))).re ≤ 1/2 := by
    have eq : (-a*((2*π:ℝ):ℂ)).re=-(a.re*(2*π)) := by
      simp [Complex.mul_re]
    rw [Complex.exp_re,eq]
    by_cases h : a.re≤1/4
    · refine (mul_le_mul_of_nonneg_left (arc hz ha pa h) (exp_pos _).le).trans ?_
      have u : exp (-(a.re*(2*π)))≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      linarith
    · have u : 2≤exp (a.re*(2*π)) := by
        linarith [add_one_le_exp (a.re*(2*π)),pi_gt_three,
          mul_le_mul_of_nonneg_right (le_of_not_ge h) pi_pos.le]
      rw [exp_neg,←one_div]
      refine (mul_le_of_le_one_right (by positivity) (cos_le_one _)).trans ?_
      exact one_div_le_one_div_of_le zero_lt_two u
  have n := (neg_le_abs _).trans
    (Complex.abs_re_le_norm (Complex.exp (-a*((2*π:ℝ):ℂ))-1))
  rw [Complex.sub_re,Complex.one_re] at n
  linarith
end Damped

end

section

namespace Damped
open Real

theorem fence {Y Y' : ℝ → ℂ} {B B' : ℝ → ℝ} {P : ℝ} (p : 0≤P)
    (d : ∀ x, HasDerivAt Y (Y' x) x) (e : ∀ x, HasDerivAt B (B' x) x)
    (bound : ∀ x, 0≤x → ‖Y' x‖ ≤ B' x) :
    ‖Y P-Y 0‖ ≤ B P-B 0 := by
  have u : ∀ x, HasDerivAt (fun t => Y t-Y 0) (Y' x) x :=
    fun x => (d x).sub_const _
  have v : ∀ x, HasDerivAt (fun t => B t-B 0) (B' x) x :=
    fun x => (e x).sub_const _
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a:=0) (b:=P) (f:=fun t => Y t-Y 0) (B:=fun t => B t-B 0)
    (fun x _ => (u x).continuousAt.continuousWithinAt) (fun x _ => (u x).hasDerivWithinAt)
    (by simp) v (fun x hx => bound x hx.1) (right_mem_Icc.mpr p)

def damp (a : ℂ) (x : ℝ) := Complex.exp (-a*(x:ℂ))

theorem damp_norm (a : ℂ) (x : ℝ) : ‖damp a x‖=exp (-a.re*x) := by
  simp [damp,Complex.norm_exp,Complex.mul_re]

theorem ddamp (a : ℂ) (x : ℝ) : HasDerivAt (damp a) (damp a x*(-a)) x := by
  simpa only [Complex.ofReal_one,mul_one] using! ((hasDerivAt_id' x).ofReal_comp.const_mul (-a)).cexp

theorem dop {Y F : ℝ → ℂ} {a : ℂ} (d : ∀ x, HasDerivAt Y (a*Y x+F x) x)
    (q x : ℝ) : HasDerivAt (fun t => damp a t*Y (q+t)) (damp a x*F (q+x)) x := by
  convert (ddamp a x).mul ((d (q+x)).scomp x ((hasDerivAt_id' x).const_add q)) using 1
    <;> try rfl
  simp
  ring

def test (b C M : ℝ) (φ : ℝ → ℝ) (q x : ℝ) :=
  exp (-b*x)*(φ (q+x)-C-6*M)+2*M*x

def testD (b C M : ℝ) (φ ψ : ℝ → ℝ) (q x : ℝ) :=
  exp (-b*x)*(ψ (q+x)+b*(C+6*M-φ (q+x)))+2*M

theorem test_deriv {φ ψ : ℝ → ℝ} (e : ∀ x, HasDerivAt φ (ψ x) x)
    (b C M q x : ℝ) :
    HasDerivAt (test b C M φ q) (testD b C M φ ψ q x) x := by
  have h := ((e (q+x)).comp x ((hasDerivAt_id' x).const_add q)).sub_const C
  have g := (((hasDerivAt_id' x).const_mul (-b)).exp.mul (h.sub_const (6*M))).add
    ((hasDerivAt_id' x).const_mul (2*M))
  convert g using 1 <;> try rfl
  simp only [testD,Function.comp_apply]
  ring

end Damped

end

section

namespace Damped
open Real
variable {Y F : ℝ → ℂ} {a z : ℂ} {μ M C : ℝ} {φ ψ : ℝ → ℝ}

theorem test_dominates (pa : 0≤a.re) (m : 0≤M) (h : μ≤6*a.re+2)
    (size : ∀ x, |φ x|≤C) (b : ∀ x, ‖F x‖ ≤ μ*M+ψ x)
    (q x : ℝ) (hx : 0≤x) :
    ‖damp a x*F (q+x)‖ ≤ testD a.re C M φ ψ q x := by
  rw [norm_mul,damp_norm]
  unfold testD
  have p := exp_pos (-a.re*x)
  have r : exp (-a.re*x) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr pa) hx)
  have g := mul_le_mul_of_nonneg_left ((abs_le.mp (size (q+x))).2) pa
  linarith [mul_le_mul_of_nonneg_left (b (q+x)) p.le,
    mul_le_mul_of_nonneg_right h (mul_nonneg p.le m),
    mul_le_mul_of_nonneg_left g p.le,
    mul_le_mul_of_nonneg_right r m]

theorem increment (a : ℂ) (m : 0≤M) (size : ∀ x, |φ x|≤C)
    (q : ℝ) :
    test a.re C M φ q (2*π)-test a.re C M φ q 0 ≤ 2*C+22*M := by
  unfold test
  rw [mul_zero,exp_zero,one_mul,add_zero]
  have f := (abs_le.mp (size (q+2*π))).2
  have c := mul_nonpos_of_nonneg_of_nonpos (exp_pos (-a.re*(2*π))).le
    (show φ (q+2*π)-C-6*M≤0 by linarith)
  linarith [(abs_le.mp (size q)).1,mul_le_mul_of_nonneg_right pi_lt_four.le m]

theorem lap (hz : z.re=1/2) (mu : μ^2=1+|z.im|) (ha : a^2=-(z+1))
    (pa : 0≤a.re) (m : 0≤M) (py : Function.Periodic Y (2*π))
    (d : ∀ x, HasDerivAt Y (a*Y x+F x) x)
    (e : ∀ x, HasDerivAt φ (ψ x) x)
    (size : ∀ x, |φ x|≤C) (b : ∀ x, ‖F x‖ ≤ μ*M+ψ x) (q : ℝ) :
    ‖Y q‖≤4*C+44*M := by
  have r := fence (p:=show 0≤2*π by positivity) (dop d q)
    (test_deriv e a.re C M q) (test_dominates pa m (speed hz mu ha pa).1 size b q)
  have c := r.trans (increment (a:=a) m size q)
  rw [py q,add_zero,show damp a 0=1 by simp [damp],one_mul,←sub_one_mul,norm_mul] at c
  have v : 1/2≤‖damp a (2*π)-1‖ := gap hz ha pa
  linarith [mul_le_mul_of_nonneg_right v (norm_nonneg (Y q))]
end Damped

end

section

namespace Damped
open Real

variable {Y F Z : ℝ → ℂ} {a z : ℂ} {μ M C : ℝ} {φ ψ : ℝ → ℝ}

theorem both (hz : z.re=1/2) (mu : μ^2=1+|z.im|) (ha : a^2=-(z+1))
    (m : 0≤M) (py : Function.Periodic Y (2*π))
    (d : ∀ x, HasDerivAt Y (a*Y x+F x) x)
    (e : ∀ x, HasDerivAt φ (ψ x) x)
    (size : ∀ x, |φ x|≤C) (b : ∀ x, ‖F x‖ ≤ μ*M+ψ x) (q : ℝ) :
    ‖Y q‖≤4*C+44*M := by
  by_cases p : 0≤a.re
  · exact lap hz mu ha p m py d e size b q
  have pa : 0≤(-a).re := by rw [Complex.neg_re]; linarith
  have per : Function.Periodic (fun x => Y (-x)) (2*π) := fun x => by
    change Y (-(x+2*π))=Y (-x)
    rw [show -(x+2*π) = -x-2*π by ring,py.sub_eq]
  have d1 (x : ℝ) : HasDerivAt (fun t => Y (-t)) (-a*Y (-x)+ -F (-x)) x := by
    convert (d (-x)).scomp x (hasDerivAt_id' x).neg using 1 <;> try rfl
    simp
  have d2 (x : ℝ) : HasDerivAt (fun t => -φ (-t)) (ψ (-x)) x := by
    convert ((e (-x)).comp x (hasDerivAt_id' x).neg).neg using 1 <;> try rfl
    simp
  have r := lap (F:=fun x => -F (-x)) (ψ:=fun x => ψ (-x)) hz mu
    (by rw [neg_sq,ha] : (-a)^2=-(z+1)) pa m per d1 d2
    (fun x => by simpa using size (-x)) (fun x => by simpa using b (-x)) (-q)
  simpa using r

/-- A bound for an integrable peak encoded by a bounded primitive,
together with a source allowed to grow like μ. -/
theorem helmholtz (hz : z.re=1/2) (mu : μ^2=1+|z.im|) (m : 0≤M)
    (py : Function.Periodic Y (2*π)) (pz : Function.Periodic Z (2*π))
    (d : ∀ x, HasDerivAt Y (Z x) x)
    (d' : ∀ x, HasDerivAt Z (F x-(z+1)*Y x) x)
    (e : ∀ x, HasDerivAt φ (ψ x) x)
    (size : ∀ x, |φ x|≤C) (b : ∀ x, ‖F x‖ ≤ μ*M+ψ x) (q : ℝ) :
    μ*‖Y q‖+‖Z q‖ ≤ 12*C+132*M := by
  have one (a : ℂ) (ha : a^2=-(z+1)) : ‖Z q+a*Y q‖≤4*C+44*M := by
    apply both (Y:=fun x => Z x+a*Y x) hz mu ha m _ _ e size b
    · intro x
      simp only [py x,pz x]
    · intro x
      convert (d' x).add ((d x).const_mul a) using 1 <;> try rfl
      linear_combination Y x * ha
  obtain ⟨a,ha⟩ := Root.choose (-(z+1))
  have lo : μ≤2*‖a‖ := by
    by_cases p : 0≤a.re
    · exact (speed hz mu ha p).2
    · have np : 0≤(-a).re := by rw [Complex.neg_re];linarith
      simpa using (speed hz mu (by rw [neg_sq,ha] : (-a)^2=-(z+1)) np).2
  have p := one a ha
  have n := one (-a) (by rw [neg_sq,ha])
  have l := norm_add_le (Z q+a*Y q) (Z q+ -a*Y q)
  have r := norm_sub_le (Z q+a*Y q) (Z q+ -a*Y q)
  rw [show Z q+a*Y q+(Z q+ -a*Y q)=2*Z q by ring,norm_mul,Complex.norm_two] at l
  rw [show Z q+a*Y q-(Z q+ -a*Y q)=2*(a*Y q) by ring,norm_mul,Complex.norm_two,norm_mul] at r
  linarith [mul_le_mul_of_nonneg_right lo (norm_nonneg (Y q))]
end Damped

end

end MigrationGeometry.Density
