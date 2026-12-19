import BernoulliFlow.InverseContinuity
import LengthGrowth.Smoothing.FrenetLimit
import OneTurnFlow.RoundTheorem

/-! # Periodic arclength coordinates up to the initial time -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq)
variable (c : ForwardImmersion) {t : ℝ}

def rad (t : ℝ) := (slice c t).length/tau
def label (t u : ℝ) := (slice c t).arclength u /rad c t
def point (t x : ℝ) := (slice c t).arclengthInverse (rad c t*x)
def X (t : ℝ) := (slice c t).position

theorem rad_eq (ht : 0≤t) : rad c t=c.length t/tau := by
  rw [rad,slice_eq c ht];rfl

theorem X_eq (ht : 0≤t) : X c t=c.position t := by rw [X,slice_eq c ht];rfl
theorem profile_all (t : ℝ) : profile c t=(slice c t).closedFrenetCurve := rfl
theorem rp (t : ℝ) : 0<rad c t := div_pos (slice c t).length_pos tp

theorem rx (t x : ℝ) : label c t (point c t x)=x := by
  rw [label,point,(slice c t).arclength_inverse_left,mul_div_cancel_left₀ _ (rp c t).ne']

theorem xr (t u : ℝ) : point c t (label c t u)=u := by
  rw [point,label,mul_div_cancel₀ _ (rp c t).ne',(slice c t).arclength_inverse_right]

theorem label_mono (t : ℝ) : StrictMono (label c t) :=
  fun _ _ h => div_lt_div_of_pos_right ((slice c t).arclength_strictMono h) (rp c t)

theorem clipped {E : Type*} [TopologicalSpace E] {f : (ℝ → ℂ) → ℝ → E}
    (h : ContinuousOn (fun z : ℝ×ℝ => f (c.position z.1) z.2) (Ici 0 ×ˢ univ)) :
    Continuous (fun z : ℝ×ℝ => f (X c z.1) z.2) :=
  h.comp_continuous ((continuous_const.max continuous_fst).prodMk continuous_snd)
    (fun z => ⟨show 0 ≤ max 0 z.1 from le_max_left _ _,mem_univ _⟩)

@[fun_prop] theorem rad_c : Continuous (rad c) :=
  (c.length_continuousOn.comp_continuous (continuous_const.max continuous_id')
    (fun z => show (0:ℝ) ≤ max 0 z from le_max_left _ _)).div_const tau

theorem label_c : Continuous (Function.uncurry (label c)) := by
  have i := intervalIntegral.continuous_parametric_primitive_of_continuous
    (a₀:=0) (μ:=volume) (f:=fun t => speed (X c t)) (clipped c c.speed_continuousOn)
  exact i.div ((rad_c c).comp continuous_fst) (fun z => (rp c z.1).ne')

theorem point_c : Continuous (Function.uncurry (point c)) :=
  inverse_joint (fun y => (label_c c).comp (continuous_id'.prodMk (continuous_const (y:=y))))
    (label_mono c) (rx c)

theorem point_time (x : ℝ) : Continuous (fun t => point c t x) :=
  by
    have i := (point_c c).comp (continuous_id'.prodMk (continuous_const (y:=x)))
    simp only [Function.comp_def,Function.uncurry] at i
    exact i

theorem point_period (t x : ℝ) : point c t (x+tau)=point c t x+c.period := by
  have l : rad c t*tau=(slice c t).length := div_mul_cancel₀ _ tp.ne'
  unfold point;rw [mul_add,l,(slice c t).inverse_add_length];rfl

theorem point_d (t x : ℝ) : HasDerivAt (point c t)
    ((speed (X c t) (point c t x))⁻¹*rad c t) x :=
  ((slice c t).inverse_hasDerivAt _).comp x (hasDerivAt_const_mul (rad c t))
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.rx
#print axioms BernoulliFlow.Evolution.xr
#print axioms BernoulliFlow.Evolution.label_c
#print axioms BernoulliFlow.Evolution.point_c
#print axioms BernoulliFlow.Evolution.point_d
