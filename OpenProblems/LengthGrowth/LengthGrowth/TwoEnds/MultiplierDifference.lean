import LengthGrowth.TwoEnds.ClampedRows

/-! # Products of roughly differentiable fields with varying bounded coefficients -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


namespace Gauge
variable {f g : ℝ → ℝ → ℝ} {p q : Forcing}

theorem act_difference {d₀ : ℝ} (cf : Continuous (Function.uncurry f))
    (cg : Continuous (Function.uncurry g)) (r : 0 ≤ d₀)
    (b : ∀ t s, Pair d₀ B (f t s) (g t s)) (p q : Forcing) :
    ‖act f p - act g q‖ ≤ B*‖p-q‖ + B*d₀*‖q‖ := by
  have e := (b 0 0).nonneg
  have t := act_spec cf e (fun t s => (b t s).left)
  have h := act_spec cg e (fun t s => (b t s).right)
  let k (t s : ℝ) := f t s - g t s
  have c : Continuous (Function.uncurry k) := cf.sub cg
  have j := act_spec c (mul_nonneg e r) (fun t s => (b t s).diff) q
  have z : act f p - act g q = act f (p-q) + act k q := by
    apply Lp.ext
    filter_upwards [(t p).1,(h q).1,(t (p-q)).1,j.1,Lp.coeFn_sub (act f p) (act g q),
      Lp.coeFn_add (act f (p-q)) (act k q),Lp.coeFn_sub p q] with i u v a m b d l
    rw [b,d,Pi.sub_apply,Pi.add_apply]
    apply Lp.ext
    filter_upwards [u,v,a,m,Lp.coeFn_sub (act f p i) (act g q i),
      Lp.coeFn_add (act f (p-q) i) (act k q i),Lp.coeFn_sub (p i) (q i)] with s o n x y w z r
    simp only [w,z,Pi.sub_apply,Pi.add_apply,o,n,x,y,l,r,k,Complex.ofReal_sub]
    ring
  rw [z]
  exact (norm_add_le _ _).trans (add_le_add (t _).2.1 j.2.1)

theorem act_zero (f : ℝ → ℝ → ℝ) : act f 0 = 0 := by
  have e : Multiplication f 0 0 := by
    filter_upwards [Lp.coeFn_zero H 2 half] with t h
    rw [h,Pi.zero_apply]
    filter_upwards [Lp.coeFn_zero ℂ 2 half] with s j
    rw [j,Pi.zero_apply,mul_zero]
  have b : ∃ q, Multiplication f 0 q := ⟨_,e⟩
  rw [act,dif_pos b]
  exact Multiplication.unique b.choose_spec e

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.act_difference
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.act_zero
