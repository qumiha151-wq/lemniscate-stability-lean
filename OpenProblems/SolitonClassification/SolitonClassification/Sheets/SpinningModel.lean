import SolitonClassification.Sheets.CircularShear

/-! # The averaged lifted trajectory records the unwrapped stress angle -/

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
def initialFrame (σ t : ℝ) : Frame := (Cycles.start σ t 1,0)

def spinModel (σ t H s : ℝ) : Frame :=
  (modelPath σ t 1 0 H s,σ*Reflection.bearing t (H*s))

theorem spin_path {σ t : ℝ} (h : Sign σ) (i : 0<t) (θ H : ℝ) :
    (read4 (turnSampler θ)).Solves force4 tube ⊤ (Cycles.center H)
      (initialFrame σ t) (spinModel σ t H) := by
  have a := seed_path h i H
  refine ⟨Prod.ext a.init (by simp [spinModel,bearing_zero i,initialFrame]),a.domain,?_⟩
  intro s u
  have r : 0<(spinModel σ t H s).1.2 := mul_pos one_pos (width_pos i _)
  rw [read_avg _ _ _ r]
  have v := a.derivative s u
  change 0<(modelPath σ t 1 0 H s).2 at r
  rw [averaged H r] at v
  have k : HasDerivAt (fun t' => σ*Reflection.bearing t t')
      (1/width t (H*s)*(-(σ*ordinate t (H*s))/3)) (H*s) := (signed_d h i (H*s)).snd.fst.snd
  have f := k.comp s ((hasDerivAt_id' s).const_mul H)
  have b : HasDerivAt (fun s => σ*Reflection.bearing t (H*s))
      ((H/(spinModel σ t H s).1.2)*(-(spinModel σ t H s).1.1.2/3)) s := by
    apply f.congr_deriv
    simp only [spinModel,modelPath,ellipsePoint,zero_add,one_mul,mul_one]
    ring
  exact v.prodMk b.hasDerivWithinAt

theorem spin_amount {t : ℝ} (i : 0<t) (k : ℕ) :
    Reflection.bearing t (elapsedAt (2*k) t)=k*π := by
  induction k with
  | zero => simp [elapsedAt,bearing_zero i]
  | succ k a =>
    rw [show elapsedAt (2*k.succ) t=elapsedAt (2*k) t+2*quarterMass t by
      unfold elapsedAt;push_cast;ring,Mirror.bearing_step i,a]
    push_cast
    ring

theorem spin_end {t : ℝ} (σ : ℝ) (i : 0<t) (k : ℕ) :
    spinModel σ t (elapsedAt (2*k) t) 1=(Cycles.start σ t 1,σ*(k*π)) := by
  rw [spinModel,Cycles.model_end,point_return _ _ i,point_zero _ _ i,mul_one,spin_amount i]
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.spin_path
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.spin_end
