import SolitonClassification.Limits.InitialValue

/-! # Section identities for arbitrary real winding and a common complex multiplier -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected Selected.Response Branch Phased

structure Selected.Response.Sample (q r ℓ : ℝ) (k : Forcing) (f : ℝ → State)
    (h : ℂ) (α : ℝ) : Prop where
  continuous : Continuous (track r k.1 f)
  regular : Continuous (fun t => flux q (full r k f t))
  finalAngle : Response.turn r (track r k.1 f) ℓ=α
  change : (∫ t in (0:ℝ)..ℓ, Averaging.value (flux q (full r k f t)) (r*t))=
    h*anchor q (k.1,f 0)

namespace Profile
variable {p : Profile} (g : p.slow.Chart)
variable {d : ℝ} (b : p.SectionAt d) {u : ℝ} {k : ℕ} (v : p.Runs g u k)
include b v

theorem angular_sample (q : ℝ) :
    Sample q p.slow.rate (span p.slow.rate k) p.perturbation (shiftState g d)
      (p.marker u) (p.totalTurn u) := by
  refine ⟨data_c g b,reading_c g b q,?_,?_⟩
  · exact (congrFun (relative_eq g b) _).trans (relative_end g v d)
  have c : Continuous (fun t => Averaging.value (flux q (observedAt g d t)) (p.slow.rate*t)) :=
    (reading_c g b q).eval ((AddCircle.continuous_mk' cycle).comp
      (continuous_const.mul continuous_id'))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => transport g b q t)
    (c.intervalIntegrable 0 (span p.slow.rate k))
  apply h.trans
  rw [final_value g v,initial_value g b,marker]
  simp only [perturbation];ring

omit b in
theorem samples (q : ℝ) :
    Sample q p.slow.rate (span p.slow.rate k) p.perturbation (path p g)
      (p.marker u) (p.totalTurn u) ∧
    Sample q p.slow.rate (span p.slow.rate k) p.perturbation
      (advance p.slow.rate (path p g)) (p.marker u) (p.totalTurn u) := by
  have e : shiftState g 0=path p g := by funext x;rw [shiftState,add_zero]
  exact ⟨e ▸ angular_sample g p.section_zero v q,angular_sample g p.section_tick v q⟩

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.angular_sample
#print axioms ClosedSimilarity.Limits.Profile.samples
