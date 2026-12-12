import LengthGrowth.ActualFlow.ReadCOne

/-! Remove the principal term once. All remaining integrals are
continuous in both variables and all local terms are measurable. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

open scoped ContDiff
variable {a : Profile} {L b m : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}


def readLinear (K v : ℝ → ℝ) (x : ℝ) :=
  linearized K v x + iteratedDeriv 4 v x

def readFar (w : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  farOperator w v x + iteratedDeriv 4 v x

theorem read_second_cont (a : Profile) : Continuous (deriv (deriv a.k)) := by
  have h := (contDiff_infty.mp a.smooth.1 2).continuous_iteratedDeriv' 2
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using h

namespace ReadOne

theorem vary (h : ReadOne u) (a : Profile) :
    Continuous (fun p : ℝ × ℝ => Quarter.variation a.k (u p.1) p.2) := by
  have b := profile a
  have c : Continuous (fun p : ℝ × ℝ => deriv (deriv a.k) p.2) :=
    (read_second_cont a).comp continuous_snd
  exact ((b.value.neg.mul h.slope).add (b.slope.mul h.value)).sub
    (continuous_const.mul (moving_integral (f := fun t r =>
      (deriv (deriv a.k) r + (a.k r)^3) * u t r)
      ((c.add (b.value.pow 3)).mul h.value)))

theorem nonlinear (h : ReadOne u) (a : Profile) :
    Continuous (fun p : ℝ × ℝ => gNonlin a.k (u p.1) p.2) := by
  have b := profile a
  exact (h.value.neg.mul h.slope).add (moving_integral
    (f := fun t x => (deriv (u t) x)^2 - 3*(a.k x)^2*(u t x)^2 -
      2*a.k x*(u t x)^3 - (u t x)^4/2)
    ((((h.slope.pow 2).sub ((continuous_const.mul (b.value.pow 2)).mul
      (h.value.pow 2))).sub ((continuous_const.mul b.value).mul (h.value.pow 3))).sub
      ((h.value.pow 4).div_const _)))

theorem lower (h : ReadOne u) (a : Profile) :
    Measurable (fun p : ℝ × ℝ => readLinear a.k (u p.1) p.2) := by
  have b := profile a
  have k := b.value.measurable
  have p := b.slope.measurable
  have q : Measurable (fun z : ℝ × ℝ => deriv (deriv a.k) z.2) :=
    (read_second_cont a).measurable.comp measurable_snd
  have e (v : ℝ → ℝ) (x : ℝ) : readLinear a.k v x =
      -(5/2) * (a.k x)^2 * deriv (deriv v) x +
      (G a.k x - 6 * a.k x * deriv a.k x) * deriv v x +
      (1/2 - 5 * a.k x * deriv (deriv a.k) x - 3 * (deriv a.k x)^2 -
        5/2 * (a.k x)^4) * v x + Quarter.variation a.k v x * deriv a.k x := by
    simp only [readLinear,linearized,iteratedDeriv_succ,iteratedDeriv_zero]
    ring
  simp only [e]
  exact ((((measurable_const.mul (k.pow_const 2)).mul h.second).add
    ((b.velocity.measurable.sub ((measurable_const.mul k).mul p)).mul
      h.slope.measurable)).add ((((measurable_const.sub ((measurable_const.mul k).mul q)).sub
        (measurable_const.mul (p.pow_const 2))).sub (measurable_const.mul (k.pow_const 4))).mul
          h.value.measurable)).add ((h.vary a).measurable.mul p)

theorem far (h : ReadOne u) (w : ℝ) :
    Measurable (fun p : ℝ × ℝ => readFar w (u p.1) p.2) := by
  have e (v : ℝ → ℝ) (x : ℝ) : readFar w v x =
      -(5/2)*deriv (deriv v) x - 2*v x - w*deriv v x := by
    simp only [readFar,farOperator,iteratedDeriv_succ,iteratedDeriv_zero]
    ring
  simp only [e]
  exact ((measurable_const.mul h.second).sub (measurable_const.mul h.value.measurable)).sub
    (measurable_const.mul h.slope.measurable)

theorem remainder (h : ReadOne u) (a : Profile) :
    Measurable (fun p : ℝ × ℝ => bNonlin a.k (u p.1) p.2) := by
  have b := profile a
  have k := b.value.measurable
  have p := b.slope.measurable
  have q : Measurable (fun z : ℝ × ℝ => deriv (deriv a.k) z.2) :=
    (read_second_cont a).measurable.comp measurable_snd
  have f := h.value.measurable
  have g := h.slope.measurable
  have j := h.second
  have y := (h.vary a).measurable
  have z := (h.nonlinear a).measurable
  unfold bNonlin localQuadratic
  fun_prop

end ReadOne

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadOne.lower
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadOne.remainder
