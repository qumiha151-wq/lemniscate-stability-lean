import BernoulliFlow.CurvatureRate

/-! # The squared distance is continuous and has smooth upper contacts -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq)
variable (c : ForwardImmersion) {t : ℝ}

def distance (t : ℝ) := gap (κ c t)
def test (s t : ℝ) := Contraction.loss (κ c t) s

theorem joint_test : Continuous (fun z : ℝ×ℝ => test c z.2 z.1) := by
  have k := (κ_joint c).comp (((continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.add (continuous_snd.comp continuous_fst))) :
      Continuous (fun p : (ℝ×ℝ)×ℝ => (p.1.1,p.2+p.1.2)))
  simp only [Function.comp_def,Function.uncurry] at k
  have y := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀:=0) (μ:=volume) (f:=fun z : ℝ×ℝ => fun x => (κ c z.1 (x+z.2)-K x)^2)
    ((k.fun_sub (K_c.comp continuous_snd)).fun_pow 2) (continuous_const (y:=tau))
  unfold test Contraction.loss
  simp only [rsq,av]
  exact y.div_const _

theorem distance_c : Continuous (distance c) := by
  have i := (isCompact_Icc (a:=0) (b:=tau)).continuous_sInf
    (f:=fun t s => test c s t) (joint_test c)
  exact i

theorem test_c (s : ℝ) : Continuous (test c s) := by
  have i := (joint_test c).comp (continuous_id'.prodMk (continuous_const (y:=s)))
  simp only [Function.comp_def] at i;exact i

theorem dist_nn (t : ℝ) : 0 ≤ distance c t := gap_nonneg (κ_c c t)
theorem dist_le (s t : ℝ) : distance c t ≤ test c s t := gap_le (κ_p c t) _
theorem dist_best (t : ℝ) : ∃ s, test c s t=distance c t := best (κ_c c t)

def responseK (s t : ℝ) :=
  av (fun x => (κ c t x-K (x-s))*forcing c t x)

theorem test_d (hf : c.IsNormalFEF) (ht : 0<t) (s : ℝ) :
    HasDerivAt (test c s) (2*clockRate c t*responseK c s t) t := by
  let f (t x : ℝ) := (κ c t x-K (x-s))^2
  let d (t x : ℝ) := 2*clockRate c t*((κ c t x-K (x-s))*forcing c t x)
  have k := (κ_joint c).sub (K_c.comp (continuous_snd.sub (continuous_const (y:=s))))
  have j := ((clock_c c).comp (continuous_fst (Y:=ℝ))).const_mul 2
  have i := hasDerivAt_intervalIntegral_of_continuousOn (F:=f) (D:=d) (a:=0) (b:=tau)
    isOpen_Ioi (k.pow 2).continuousOn
    (j.continuousOn.mul (k.continuousOn.mul ((forcing_joint c).mono
      (fun _ h => ⟨h.1,mem_univ _⟩)))) (by
        intro u hu x _
        apply (((κ_time c hf hu x).sub_const (K (x-s))).pow 2).congr_deriv
        unfold d;push_cast;ring) (mem_Ioi.mpr ht)
  rw [show test c s=(fun u => av (f u)) from funext (fun u => loss_fixed (κ_p c u) s)]
  have u := i.div_const tau
  change HasDerivAt (fun u => av (f u)) (av (d t)) t at u
  unfold d at u
  rw [av_sm] at u
  exact u
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.distance_c
#print axioms BernoulliFlow.Evolution.dist_best
#print axioms BernoulliFlow.Evolution.test_d
