import Migration.HalfLower
import Migration.HalfPath

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Flow Evolution
open Flow.SmoothPeriodicImmersion

variable {γ : ℝ → ℝ → ℂ} {ρ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
  {B : Members} {A : ℝ → ℝ → ℝ → ℝ} {s c H : ℝ} {θ : ℝ → ℝ → ℝ}

variable {a b M r : ℝ}

/-- The limit from positive times avoids all requirements on the
spatial derivatives of the Jacobi field at the launch itself. -/
theorem close_weight {a b d W : ℝ} (ab : a < b) (m : ℕ)
    (le : ∀ t ∈ Ioo a b, d * eighth (b-t)^m ≤ W) :
    d * eighth (b-a)^m ≤ W := by
  have con : Continuous (fun t => d * eighth (b-t)^m) :=
    continuous_const.mul ((eighth_cont.comp (continuous_const.sub continuous_id')).pow m)
  have sub : Ioo a b ⊆ {t | d * eighth (b-t)^m ≤ W} := fun t ht => le t ht
  have h := closure_minimal sub (isClosed_le con continuous_const)
  rw [closure_Ioo ab.ne] at h
  exact h (left_mem_Icc.mpr ab.le)

/-- Universal bounds for the physical variation read in the natural
clock. All input bounds may start strictly after the left endpoint. -/
theorem jacobi_window (p : Evolution γ ρ f B A) (pos : 0 < ρ s) (h : 0 < H)
    (q : PhasePath H θ) (init : θ 0 = f s) (c : ℝ)
    (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ H) (mp : 0 ≤ M)
    (hr : 3 ≤ r) (short : b-a ≤ span r)
    (en : ∀ t ∈ Ioc a b, mass B c s (runTime (ρ s) θ t) ≤
      PhysicalModes.period * radiusFromPhase (ρ s) θ t * M^2)
    (co : ∀ t ∈ Ioo a b, Coefficients r (θ t)) (x : ℝ) :
    let Z := response B c s (runTime (ρ s) θ b)
    |Z x| * eighth (b-a) ≤ 2*M ∧
    |iteratedDeriv 2 Z x| * eighth (b-a)^5 ≤ 2*M := by
  let Z := responsePath B c s (ρ s) θ
  have step (d : ℝ) (hd : d ∈ Ioo a b) :
      |Z b x| * eighth (b-d) ≤ 2*M ∧
      |iteratedDeriv 2 (Z b) x| * eighth (b-d)^5 ≤ 2*M := by
    have ep : EnergyPath d b Z (fun t => lower (θ t) (Z t)) M :=
      response_path p pos h q init c (ha.trans_lt hd.1) hb mp
        (fun t ht => en t ⟨hd.1.trans_le ht.1,ht.2⟩)
    apply ep.smoothing hr ((sub_le_sub_left hd.1.le b).trans short) _ b (right_mem_Icc.mpr hd.2.le) x
    intro t ht
    exact (co t ⟨hd.1.trans ht.1,ht.2⟩).dominated (by linarith only [hr]) (Z t)
  constructor
  · simpa only [pow_one,Z,responsePath] using close_weight (d:=|Z b x|) (W:=2*M) ab 1
      (fun t ht => by rw [pow_one]; exact (step t ht).1)
  · exact close_weight ab 5 (fun t ht => (step t ht).2)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.close_weight
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.jacobi_window
