import SolitonClassification.Limits.SlowData

/-! # A complex phase observable with the derived cubic as its exact mean -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

open Averaging

def cubic (x y : ℝ) : ℂ := (drift.re x y:ℂ)+(drift.im x y:ℂ)*Complex.I

def observation (x y : ℝ) (a : ℂ) :=
  a • Averaging.pair (secondRe x y) (secondIm x y)

theorem observation_mean (x y : ℝ) (a : ℂ) :
    mean (observation x y a)=a*cubic x y := by
  rw [observation,mean_spin,mean_pair,(second_mean _ _).1,(second_mean _ _).2];rfl

theorem observation_cd :
    ContDiff ℝ ω (fun z : (ℝ × ℝ) × ℂ => observation z.1.1 z.1.2 z.2) := by
  have h (q : Quad) : ContDiff ℝ ω (fun z : ℝ × ℝ => residual q z.1 z.2) := by
    unfold residual X₁ X₂ Quad.dx Quad.dy Quad.val fast R W L
    fun_prop
  have f : ContDiff ℝ ω (fun z : ℝ × ℝ => secondRe z.1 z.2) :=
    (h _).sub (by unfold B₂ R L Quad.val;fun_prop)
  have g : ContDiff ℝ ω (fun z : ℝ × ℝ => secondIm z.1 z.2) :=
    (h _).add (by unfold B₂ R L Quad.val;fun_prop)
  have u := f.comp (contDiff_fst (F:=ℂ))
  have v := g.comp (contDiff_fst (F:=ℂ))
  exact contDiff_snd.smul ((embed.contDiff.comp u).add
    ((embed.contDiff.comp v).const_smul Complex.I))

def Slow.density (z : Slow) (t : ℝ) :=
  ((z.speed t/z.w t:ℝ):ℂ)*z.axis t*cubic (z.x t) (z.y t)

def Slow.signal (z : Slow) (t : ℝ) :=
  observation (z.x t) (z.y t) (((z.speed t/z.w t:ℝ):ℂ)*z.axis t)

def Arc.weight (p : Arc) (m t : ℝ) :=
  observation (p.x t) (p.y t) (((m/p.w t:ℝ):ℂ)*spin (2*p.ψ t))

theorem Arc.weight_at (p : Arc) (m t : ℝ) : Averaging.value (p.weight m t) (p.θ t)=
    ((m/p.w t:ℝ):ℂ)*p.remainder t := by
  rw [weight,observation,Averaging.value,ContinuousMap.smul_apply,smul_eq_mul,
    mul_assoc,←Averaging.value,pair_at]
  rfl

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.observation_mean
#print axioms ClosedSimilarity.Limits.Selected.observation_cd
#print axioms ClosedSimilarity.Limits.Selected.Arc.weight_at
