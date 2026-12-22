import Migration.Carrier.Evolution.KernelProduct

/-! # The signed time integral solves each impulse equation with exactly one source coefficient -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d : ℝ} {c : ℝ × ℝ → ℝ} {s t r x : ℝ} {σ ν : ℝ}
variable {a b : ℝ} {n : ℤ} {f : ℝ → ℂ}

def response (K : ℝ → ℝ → ℂ) (a : ℝ) (f : ℝ → ℂ) (t : ℝ) :=
  ∫ s in a..t, K t s * f s

theorem response_start (L : ℝ → ℝ → ℂ) (a : ℝ) (f : ℝ → ℂ) :
    response L a f a = 0 := by simp [response]

theorem response_cont {L : ℝ → ℝ → ℂ} (u : Continuous (Function.uncurry L))
    (h : Continuous f) (a : ℝ) : Continuous (response L a f) :=
  varying_continuous (F := fun p => L p.1 p.2*f p.2)
    (u.mul (h.comp continuous_snd)) continuous_const continuous_id

theorem response_add {L : ℝ → ℝ → ℂ} (u : Continuous (Function.uncurry L))
    {g : ℝ → ℂ} (h : Continuous f) (j : Continuous g) (a : ℝ) :
    response L a (f+g) = response L a f + response L a g := by
  funext t
  have c : Continuous (L t) := u.comp ((continuous_const (y := t)).prodMk continuous_id)
  simp only [response,Pi.add_apply,mul_add]
  exact intervalIntegral.integral_add ((c.mul h).intervalIntegrable ..)
    ((c.mul j).intervalIntegrable ..)

theorem response_mul (L : ℝ → ℝ → ℂ) (a : ℝ) (r : ℂ) (f : ℝ → ℂ) :
    response L a (r • f) = r • response L a f := by
  funext t
  simp only [response,Pi.smul_apply,smul_eq_mul,mul_left_comm (L t _) r,
    intervalIntegral.integral_const_mul]

theorem Rate.response_deriv (h : Rate c A B d) (σ ν : ℝ) (n : ℤ) (a : ℝ)
    (j : Continuous f) (t : ℝ) :
    HasDerivAt (response (K c σ ν n) a f)
      ((Pi.single 0 1 : ℤ → ℂ) n * f t - ν * response (W c σ ν n) a f t) t := by
  have k := h.K_cont σ ν n
  have w := h.W_cont σ ν n
  have p := triangle_deriv (F := fun z => K c σ ν n z.1 z.2 * f z.2)
    (G := fun z => (-(ν:ℂ)*W c σ ν n z.1 z.2)*f z.2)
    (k.mul (j.comp continuous_snd))
    ((continuous_const.mul w).mul (j.comp continuous_snd))
    (fun y x => (h.K_deriv σ ν n y x).mul_const (f x)) a t
  apply p.congr_deriv
  simp only [response,K_diagonal,mul_assoc,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_neg,neg_mul,sub_eq_add_neg]

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.response_cont
#print axioms MigrationGeometry.Carrier.Evolution.response_add
#print axioms MigrationGeometry.Carrier.Evolution.response_mul
#print axioms MigrationGeometry.Carrier.Evolution.Rate.response_deriv
