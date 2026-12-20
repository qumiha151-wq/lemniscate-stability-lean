import LengthGrowth.TwoEnds.NormalProjection
import LengthGrowth.ActualFlow.CorrectorJoint

/-! # Two exact columns with right-hand support, independent of the left endpoint -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows LengthGrowth.RotatingFront.Rows.Join

open Real

variable {a : Profile} {M L R : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

open LengthGrowth.Inflections

open Corrector

variable {D C B N : ℝ} {w v : ℝ → ℝ}

def trialChange (L C : ℝ) (w v : ℝ → ℝ) (z : ℝ × ℝ) (x : ℝ) :=
  z.1*w (L-x)+(z.2-C*z.1)*v (L-x)

theorem trial_sub (L C : ℝ) (w v : ℝ → ℝ) (z z' : ℝ × ℝ) :
    trialChange L C w v z - trialChange L C w v z' = trialChange L C w v (z-z') := by
  funext x
  simp only [Pi.sub_apply,trialChange,Prod.fst_sub,Prod.snd_sub]
  ring

theorem pair_integral (h : Continuous f) (j : Continuous g) (b c L : ℝ) :
    (∫ x in (0:ℝ)..L, b*f x+c*g x) =
      b*(∫ x in (0:ℝ)..L, f x) + c*(∫ x in (0:ℝ)..L, g x) := by
  rw [intervalIntegral.integral_add ((h.intervalIntegrable _ _).const_mul b)
    ((j.intervalIntegrable _ _).const_mul c),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

theorem trial_exact (p : UnitMass L B w) (q : Normalized L N v) (s : Sensor L D C k)
    (z : ℝ × ℝ) : observables L k (trialChange L C w v z) = z := by
  let f := fun x => w (L-x)
  let g := fun x => v (L-x)
  have a : Continuous f := p.smooth.continuous.comp (continuous_const.sub continuous_id)
  have b : Continuous g := q.smooth.continuous.comp (continuous_const.sub continuous_id)
  have i : observables L k f = (1,C) := (reverse_observables p.outside s.circle).trans
    (Prod.ext p.mass (p.response C))
  have j : observables L k g = (0,1) := (reverse_observables q.outside s.circle).trans
    (Prod.ext q.mass (q.response C))
  simp only [observables,Prod.mk.injEq] at i j
  have r (x) : k x*trialChange L C w v z x =
      z.1*(k x*f x)+(z.2-C*z.1)*(k x*g x) := by unfold trialChange f g; ring
  apply Prod.ext
  · change (∫ x in (0:ℝ)..L, z.1*f x+(z.2-C*z.1)*g x) = z.1
    rw [pair_integral a b,i.1,j.1]
    ring
  change (∫ x in (0:ℝ)..L, k x*trialChange L C w v z x) = z.2
  simp_rw [r]
  rw [pair_integral (f:=fun x => k x*f x) (g:=fun x => k x*g x)
    (s.cont.mul a) (s.cont.mul b),i.2,j.2]
  ring

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.trial_sub
#print axioms LengthGrowth.TwoEnds.trial_exact
