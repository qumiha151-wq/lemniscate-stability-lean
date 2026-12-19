import BernoulliFlow.LengthLimit

/-! # The limiting scale-invariant energy is exactly 36 pi -/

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

open Smoothing (slice slice_eq Family)
variable {c : ForwardImmersion} {s t : ℝ}

theorem Inside.bending_limit (a : Inside c s) :
    Tendsto (fun t => 2*c.normalizedProduct t) atTop (𝓝 (36*π)) := by
  have cmp := (a.compare_κ.pow 2).avg (fun t => by fun_prop)
    (fun t => (ref_c c K_c t).fun_pow 2)
  have i : Tendsto (fun t => av (fun x => κ c t x^2)-av (fun x => ref c K t x^2))
      atTop (𝓝 0) := cmp.err.at_label a (fun _ => 0)
  have j := (i.const_mul (tau^2)).add_const (36*π)
  rw [mul_zero,zero_add] at j
  apply j.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have u : av (fun x => ref c K t x^2)=av (fun x => K x^2) :=
    ref_avg c (g:=fun x => K x^2) (fun x => by dsimp only;rw [K_p]) t
  rw [u,←rsq,←rsq,←product_κ c ht,K_energy]
  unfold tau;field_simp [pi_pos.ne'];ring

theorem low_energy (hf : c.IsNormalFEF) (z : turn c=0) (hs : 0≤s)
    (b : 2*c.normalizedProduct s≤4*π^2+74) :
    (∀ t≥s, distance c t ≤ distance c s*exp (-0.058*(time c t-time c s))) ∧
    (∀ i, Rapid c (errorJ c i)) ∧
    Tendsto (fun t => 2*c.normalizedProduct t) atTop (𝓝 (36*π)) ∧
    Tendsto (fun t => c.length t/t^((1:ℝ)/4)) atTop (𝓝 ((30:ℝ)^((1:ℝ)/4)*Model.ell)) := by
  have a := from_energy c hf z hs b
  exact ⟨fun _ h => decay c hf z hs a.close h,a.jet_decay,a.bending_limit,a.length_limit⟩
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.Inside.bending_limit
#print axioms BernoulliFlow.Evolution.low_energy
