import PhaseHullFlow.StrictComparison

/-! # Controlling both derivatives by the existing phase tests -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

def dot (A B x y : ℝ) := A*x+B*y
def along (A B : ℝ) (f g : ℝ → ℝ) := fun x => dot A B (f x) (g x)
def projected (A B : ℝ) (X Y : ℝ → ℝ → ℝ) := fun t => along A B (X t) (Y t)

theorem unit_dot (h : A^2+B^2=1) (x y : ℝ) : dot A B x y ^ 2 ≤ x^2+y^2 := by
  unfold dot
  nlinarith only [congrArg (fun z => z*(x^2+y^2)) h,sq_nonneg (A*y-B*x)]

theorem unit_mod (h : A^2+B^2=1) (x y : ℝ) : |dot A B x y| ≤ |x|+|y| := by
  have m := unit_dot h x y
  nlinarith only [m,sq_abs x,sq_abs y,sq_abs (dot A B x y),abs_nonneg x,abs_nonneg y,
    abs_nonneg (dot A B x y),mul_nonneg (abs_nonneg x) (abs_nonneg y)]

theorem along_ac (A B : ℝ) (a : AbsolutelyContinuousOnInterval f 0 P)
    (b : AbsolutelyContinuousOnInterval g 0 P) :
    AbsolutelyContinuousOnInterval (along A B f g) 0 P :=
  (a.const_mul A).fun_add (b.const_mul B)

theorem along_sq (A B : ℝ) (a : Sq P f) (b : Sq P g) : Sq P (along A B f g) :=
  sq_sum (sq_mul A a) (sq_mul B b)

theorem along_norm (p : 0<P) (h : A^2+B^2=1) (a : Sq P f) (b : Sq P g) :
    normSq P (along A B f g)≤normSq P f+normSq P g := by
  unfold normSq
  rw [←intervalIntegral.integral_add a.2 b.2]
  exact intervalIntegral.integral_mono_on p.le (along_sq A B a b).2 (a.2.add b.2)
    (fun _ _ => unit_dot h _ _)

theorem along_deriv (A B : ℝ) (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ g x) :
    deriv (along A B f g) x=dot A B (deriv f x) (deriv g x) :=
  ((a.hasDerivAt.const_mul A).fun_add (b.hasDerivAt.const_mul B)).deriv

end

/-! ## Square-integrable derivatives of scalar coordinates -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

theorem test_compare (p : 0<P) (a : AbsolutelyContinuousOnInterval f 0 P)
    (i : Tested P d g) (j : Tested P d l)
    (r : ∀ᵐ s,s∈uIoc 0 P → deriv f s^2≤deriv g s^2+deriv l s^2) :
    Tested P (2*d) f := by
  have c := i.1.2.add j.1.2
  have b := a.intervalIntegrable_deriv
  have B : IntervalIntegrable (fun s => deriv f s^2) volume 0 P := by
    apply c.mono_fun' (b.def'.aestronglyMeasurable.pow 2)
    filter_upwards [ae_restrict_of_ae r,ae_restrict_mem measurableSet_uIoc] with s m v
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact m v
  have z := compare p B c r
  rw [intervalIntegral.integral_add i.1.2 j.1.2] at z
  refine ⟨⟨b,B⟩,?_⟩
  have y := i.2
  have w := j.2
  unfold normSq at *
  linarith only [z,y,w]

theorem tangent_test (p : 0<P) (h : A^2+B^2=1)
    (a : AbsolutelyContinuousOnInterval f 0 P) (b : AbsolutelyContinuousOnInterval g 0 P)
    (i : Tested P d (fun x => -2*f x)) (j : Tested P d (fun x => -2*g x)) :
    Tested P (2*d) (along A B f g) := by
  apply test_compare p (along_ac A B a b) i j
  filter_upwards [a.ae_differentiableAt,b.ae_differentiableAt] with s y w v
  have l := uIoc_subset_uIcc v
  rw [along_deriv _ _ (y l) (w l),((y l).hasDerivAt.const_mul (-2)).deriv,
    ((w l).hasDerivAt.const_mul (-2)).deriv]
  nlinarith only [unit_dot h (deriv f s) (deriv g s),sq_nonneg (deriv f s),sq_nonneg (deriv g s)]

end

/-! ## The coefficient derivative from the existing length tests -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

def fieldW (z : Slice P) := fun x => z.u x^4

theorem stress_test (i : Tested P d (z.grad 1 K z.x)) (j : Tested P d (z.grad 1 K z.y)) :
    Tested P (2*d) (fieldW z) := by
  apply test_compare z.period (ac_pow z.au.1 4) i j
  filter_upwards [z.au.1.ae_differentiableAt,z.ax.1.ae_differentiableAt,z.ay.1.ae_differentiableAt]
    with s a b c v
  have k := uIoc_subset_uIcc v
  have l := (a k).hasDerivAt.fun_pow 4
  have h : deriv (fieldW z) s=dot (z.x s) (z.y s)
      (deriv (z.grad 1 K z.x) s) (deriv (z.grad 1 K z.y) s) := by
    have g : HasDerivAt (fun t => 1*z.u t^4-K) (deriv (fieldW z) s) s := by
      unfold fieldW
      rw [l.deriv]
      simpa only [one_mul] using l.sub_const K
    unfold Slice.grad
    rw [(g.fun_mul (b k).hasDerivAt).deriv,
      (g.fun_mul (c k).hasDerivAt).deriv]
    unfold dot
    linarith only [congrArg (fun x => x*deriv (fieldW z) s) (z.unit s),
      congrArg (fun x => x*(1*z.u s^4-K)) (z.orthogonal s (b k) (c k))]
  unfold fieldW at h
  rw [h];exact unit_dot (z.unit s) _ _

theorem stress_floor (h : 0<d) (q : 1/z.u x^2≤d) : (d^2)⁻¹≤fieldW z x := by
  have v := pow_le_pow_left₀ (by positivity) q 2
  rw [div_pow,one_pow,←pow_mul] at v
  have u := z.positive x
  unfold fieldW
  field_simp at v ⊢
  norm_num at v
  linarith only [v]

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.unit_dot
#print axioms MigrationGeometry.PhaseHulls.along_norm
#print axioms MigrationGeometry.PhaseHulls.test_compare
#print axioms MigrationGeometry.PhaseHulls.tangent_test
#print axioms MigrationGeometry.PhaseHulls.stress_test
#print axioms MigrationGeometry.PhaseHulls.stress_floor
