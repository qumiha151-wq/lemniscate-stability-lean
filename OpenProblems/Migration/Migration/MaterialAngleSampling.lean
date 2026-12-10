import Migration.MaterialAnglePeriod
import Migration.RestartGaugeEndpoint

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.MaterialAngle
open Flow PhysicalModes

private theorem space_jets {J:Set ℝ} (op:IsOpen J) {f:ℝ→ℝ→ℂ}
    (sm:ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>f z.1 z.2) (J ×ˢ (univ:Set ℝ))) (k:ℕ) :
    ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>iteratedDeriv k (f z.1) z.2) (J ×ˢ (univ:Set ℝ)) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using sm
  | succ k ih =>
    simpa only [iteratedDeriv_succ] using
      joint_smooth_deriv_space op (f:=fun t=>iteratedDeriv k (f t)) ih

private theorem sample_continuous {J:Set ℝ} {h:ℝ} (u:ℝ→ℝ→ℂ)
    (cu:ContinuousOn (fun y:ℝ×ℝ=>u y.1 y.2) (J ×ˢ (univ:Set ℝ)))
    (clock:ℝ→ℝ) (cc:Continuous clock) (inside:∀τ∈Icc 0 h,clock τ∈J) :
    Continuous (fun z:Icc (0:ℝ) h × ℝ=>u (clock z.1.val) z.2) := by
  let g : (Icc (0:ℝ) h × ℝ)→ℝ×ℝ := fun z=>(clock z.1.val,z.2)
  have cg : Continuous g := ((cc.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd
  have maps : ∀z, g z∈J ×ˢ (univ:Set ℝ) := fun z=>⟨inside _ z.1.property,mem_univ _⟩
  exact cu.comp_continuous cg maps

private theorem sample_jet {J:Set ℝ} {h:ℝ} (op:IsOpen J) (f:ℝ→ℝ→ℂ) (k:ℕ)
    (sm:ContDiffOn ℝ ∞ (fun y:ℝ×ℝ=>f y.1 y.2) (J ×ˢ (univ:Set ℝ)))
    (clock:ℝ→ℝ) (cc:Continuous clock) (inside:∀τ∈Icc 0 h,clock τ∈J) :
    Continuous (fun z:Icc (0:ℝ) h × ℝ=>iteratedDeriv k (f (clock z.1.val)) z.2) :=
  sample_continuous (fun r=>iteratedDeriv k (f r)) (space_jets op sm k).continuousOn clock cc inside

/-- Sampling a smooth periodic angle along a continuous clock gives joint continuity of
both the angle and its fourth spatial derivative up to the closed slab endpoints. -/
def sampledSlab {J:Set ℝ} (op:IsOpen J) {h:ℝ} (θ:ℝ→ℝ→ℝ)
    (sm:ContDiffOn ℝ ∞ (Function.uncurry θ) (J ×ˢ (univ:Set ℝ)))
    (per:∀r∈J,Function.Periodic (θ r) PhysicalModes.period)
    (clock:ℝ→ℝ) (cc:Continuous clock) (inside:∀τ∈Icc 0 h,clock τ∈J) : SmoothSlab h := by
  let f : ℝ→ℝ→ℂ := fun r s=>(θ r s:ℂ)
  have restated : ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>θ z.1 z.2) (J ×ˢ (univ:Set ℝ)) := by
    convert sm using 1
    funext ⟨r,s⟩
    rfl
  have smooth : ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>f z.1 z.2) (J ×ˢ (univ:Set ℝ)) := by
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn restated
  refine {angle:=fun t=>f (clock t.val), continuous:=?_, periodic:=?_, smooth:=?_, continuousFourth:=?_}
  · exact sample_continuous f smooth.continuousOn clock cc inside
  · intro t x
    exact congrArg Complex.ofReal (per _ (inside _ t.property) x)
  · intro t
    have slice : ContDiff ℝ ∞ (f (clock t.val)) := joint_smooth_space_slice (f:=f) smooth (inside _ t.property)
    exact slice.of_le (m:=4) (by decide)
  · exact sample_jet op f 4 smooth clock cc inside

end MigrationGeometry.RestartDuhamel.MaterialAngle
#print axioms MigrationGeometry.RestartDuhamel.MaterialAngle.sampledSlab
