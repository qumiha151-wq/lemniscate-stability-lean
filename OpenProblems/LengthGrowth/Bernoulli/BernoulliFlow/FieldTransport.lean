import BernoulliFlow.SpatialDrift

/-! # A chain rule for arbitrary material observables -/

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

def domain := Ioi (0:ℝ) ×ˢ (univ : Set ℝ)

theorem interior_mem (ht : 0<t) (u : ℝ) : domain ∈ 𝓝 (t,u) :=
  (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht,mem_univ _⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : (ℝ → ℂ) → ℝ → E}

omit [NormedSpace ℝ E] in
theorem lifted_field
    (h : ContinuousOn (fun z : ℝ × ℝ => P (c.position z.1) z.2) domain) :
    ContinuousOn (fun z : ℝ × ℝ => P (X c z.1) (point c z.1 z.2)) domain := by
  apply ContinuousOn.congr (ContinuousOn.comp h (continuous_fst.prodMk (point_c c)).continuousOn
    (show MapsTo (fun z : ℝ×ℝ => (z.1,point c z.1 z.2)) domain domain from
      fun _ w => ⟨w.1,mem_univ _⟩))
  intro z hz
  dsimp only
  rw [X_eq c (show 0<z.1 from hz.1).le];rfl

theorem observable_d (hf : c.IsNormalFEF) (ht : 0<t) (x : ℝ)
    (h : ContDiffOn ℝ ∞ (fun z : ℝ×ℝ => P (c.position z.1) z.2) domain)
    {a : E} (p : HasDerivAt (fun s => P (c.position s) (point c t x)) a t) :
    HasDerivAt (fun s => P (X c s) (point c s x))
      (a+(-(clockRate c t*drift c t x)*rad c t) •
        arcDerivative (X c t) (P (X c t)) (point c t x)) t := by
  have d := (h.contDiffAt (interior_mem ht (point c t x))).differentiableAt (by simp)
  have dx : DifferentiableAt ℝ (P (c.position t)) (point c t x) :=
    d.comp (point c t x) ((hasDerivAt_const _ t).prodMk (hasDerivAt_id' _)).differentiableAt
  have u := material_chain (f:=fun s => P (c.position s)) (u:=fun s => point c s x)
    d p dx.hasDerivAt (point_rate c hf ht x)
  apply HasDerivAt.congr_of_eventuallyEq _ (show
    (fun s => P (X c s) (point c s x)) =ᶠ[𝓝 t] (fun s => P (c.position s) (point c s x)) by
      filter_upwards [lt_mem_nhds ht] with s hs;rw [X_eq c hs.le])
  apply u.congr_deriv
  rw [arcDerivative,smul_smul,div_eq_mul_inv,speedX,X_eq c ht.le]
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.lifted_field
#print axioms BernoulliFlow.Evolution.observable_d
