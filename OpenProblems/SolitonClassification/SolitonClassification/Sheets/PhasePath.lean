import SolitonClassification.Sheets.FinitePhase

/-! # A continuous family of scaled arcs on a fixed phase interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

abbrev Lift := Start Coeff Frame

theorem phase_section (θ r : ℝ) {z : Frame} (i : 0<z.1.2) :
    ∃ S : Lift → Family.Path Frame, ContinuousAt S ((0,0),z) ∧
      ∀ᶠ w in 𝓝 (((0,0),z) : Lift), ScaledPath (probe θ r) (windowForce r)
        (admissibleAt r) w (slice (S w) ⊤) := by
  let a (w : Lift) : Family.Data Lift := Family.constant w
  let y (_ : Lift) : Family.Data Frame := Family.constant 0
  have e : ((0,0),z)∈admissibleAt r := in_arena _ i
  let p : Lift := ((0,0),z)
  have b : (probe θ r).Solves (windowForce r ∘ inflate)
      (inflate ⁻¹' admissibleAt r) ⊤ (a p ⊤) (y p ⊤)
      (frozen (probe θ r) (windowForce r ((0,0),z))) := frozen_solves _ _ e
  have d : ContDiff ℝ ∞ a := by unfold a;fun_prop
  obtain ⟨_,S,_,h⟩ := b.averaging (a:=p) (q:=a) (x:=y)
    ((admissible_open _).preimage inflate_smooth.continuous)
    ((window_cd r).comp inflate_smooth.contDiffOn (fun _ m => m))
    (Eventually.of_forall fun _ => d.contDiffAt)
    (Eventually.of_forall fun _ => contDiffAt_const)
  exact ⟨S,h.self_of_nhds.1.continuousAt,h.mono fun _ t => t.2 ⊤ le_top⟩

theorem phase_correct {p : Profile} {g : p.slow.Chart} {a d θ r : ℝ}
    (k : Safe g) (v : At p d θ) {u : ℝ → Frame}
    (w : ScaledPath (probe θ r) (windowForce r) (admissibleAt r)
      ((p.H⁻¹,forcingOf p),frameAt g a d) u)
    {t : ℝ} (j : t∈Icc (0:ℝ) 1) :
    p.H • (frameAt g a (windowTime p (r*t)+d)-frameAt g a d)=u t := by
  have e := (window_solution g k v a r).unique w.unscale (admissible_open r)
    (show ContDiffOn ℝ ∞ (drive (windowForce r) p.H⁻¹) (admissibleAt r) by
      unfold drive
      exact (window_cd r).const_smul p.H⁻¹) j
  have m : windowTime p (r*t)=windowTime p r*t := by unfold windowTime;ring
  rw [m,←chartArc,e,add_sub_cancel_left,smul_inv_smul₀ p.Hp.ne']

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.phase_section
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.phase_correct
