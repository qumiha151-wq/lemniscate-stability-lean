import SolitonClassification.Gap.CenteredWave

/-! # A degree bound for the slow derivative of any periodic polynomial primitive -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

def Transport (n : ℕ) (F : ℝ → ℝ → Wave) :=
  ∃ g, Size (n+1) g ∧ ∀ s t, HasDerivAt (reverseSample F s)
    (s.σ t*(g s t+s.A.phaseSpeed s.ε t*(averaged F s t-sampled F s t))) t

namespace Transport
variable {F G : ℝ → ℝ → Wave} {n : ℕ}

theorem term {f : ℝ → ℝ → ℝ} (h : Coefficient n f) (P : Wave) :
    Transport n (fun x y => f x y • P) := by
  obtain ⟨u,v,q⟩ := h.speed
  refine ⟨_,v.mul (Size.wave (reverseP P)),fun s t => ?_⟩
  have j : reverseSample (fun x y => f x y • P) s =
      fun t => sampleScalar f s t*read s.A (reverseP P) t := by
    funext x
    rw [reverseSample,Arc.sample,reverseP_scale,at_scale]
    rfl
  rw [j]
  apply ((q s t).mul (s.A.from_phase (s.orbit t) (reverseP_d P))).congr_deriv
  simp only [sampleScalar,averaged,map_smul,smul_eq_mul,sampled,Arc.sample,read,at_scale,at_osc]
  ring

theorem add (h : Transport n F) (k : Transport n G) :
    Transport n (fun x y => F x y+G x y) := by
  obtain ⟨u,p,q⟩ := h
  obtain ⟨v,r,b⟩ := k
  refine ⟨_,p.add r,fun s t => ?_⟩
  have j : reverseSample (fun x y => F x y+G x y) s =
      fun t => reverseSample F s t+reverseSample G s t := by
    funext x
    simp only [reverseSample,Arc.sample,reverseP_add,at_add]
  rw [j]
  apply ((q s t).add (b s t)).congr_deriv
  simp only [averaged,map_add,sampled,Arc.sample,at_add]
  ring

end Transport

theorem Degree.transport {F : ℝ → ℝ → Wave} {n : ℕ} (h : Degree n F) : Transport n F := by
  induction h with
  | term c P => exact Transport.term c P
  | add _ _ a b => exact a.add b

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Degree.transport
