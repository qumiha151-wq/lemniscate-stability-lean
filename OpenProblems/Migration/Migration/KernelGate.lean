import Migration.ClockworkFinal

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace Panel

open Evolution HeightWeight

variable (P : ℕ → Panel) (k : ℕ → ℝ) (G W : Test)

/-- A continuation principle with arbitrary strict and closed tests.
Neither test has to be a norm, or use a preassigned spatial label. -/
structure Gate : Prop where
  op : ∀ j ≤ 453, ∀ i ≤ j, IsOpen {z | G j i z}
  cl : ∀ j ≤ 453, ∀ i ≤ j, IsClosed {z | W j i z}
  relax : ∀ j i z, G j i z → W j i z
  origin : ∀ j ≤ 453, G j j (0,0)
  glue : ∀ j < 453, ∀ i ≤ j, ∀ s ∈ Icc 0 (P i).S, G j i ((P j).S,s) → G (j+1) i (0,s)
  test : ∀ j ≤ 453, ∀ a ∈ Ioo 0 (P j).S, AllSlices P (Guarded P G) j a →
    (P j).SliceTest ((P j).orbit a) ((P j).t a) (k j) a ∧
    ∀ i < j, (P i).SliceTest ((P j).orbit a) ((P j).t a) (k i) (P i).S

def Improves : Prop :=
  ∀ j ≤ 453, ∀ a ∈ Ioc 0 (P j).S, Before P (Guarded P G) j a →
    Prior P k j a → Safe P j a → AllSlices P W j a → AllSlices P G j a

variable {P k G W}

theorem Plan.continue_test (p : Plan P k) (gate : Gate P k G W) (step : Improves P k G W)
    (j : ℕ) (hj : j ≤ 453) : ∀ a ∈ Icc 0 (P j).S, AllSlices P (Guarded P G) j a := by
  have tracked (i : ℕ) (hi : i ≤ 453) (v : ℝ) (hv : v ∈ Ioo 0 (P i).S)
      (g : AllSlices P (Guarded P G) i v) : Tracked P k i v :=
    (gate.test i hi v hv g).elim (fun own old => p.track hi hv own old)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro b hb
    by_contra bad
    obtain ⟨a,ha,fail,good⟩ := first_contact P (Guarded P G)
      (fun i hi => open_guard (gate.op j hj i hi)) hb bad
    have before : Before P (Guarded P G) j a :=
      ⟨fun i hi => ih i hi (by omega),good⟩
    have q : Prior P k j a := by
      constructor
      · intro i hi v hv
        exact tracked i (by omega) v hv (before.complete i hi v (Ioo_subset_Icc_self hv))
      · intro v hv
        exact tracked j hj v ⟨hv.1,hv.2.trans_le ha.2⟩ (good v ⟨hv.1.le,hv.2⟩)
    have safe : Safe P j a := by
      intro i hi s hs sub
      exact (p.compare hi hj hs ha sub q).trans_lt (by linarith only [cumulative_le hj])
    have strict : AllSlices P G j a := by
      rcases ha.1.eq_or_lt with zero|positive
      · subst a
        intro i hi s hs w
        rcases hi.eq_or_lt with e|l
        · subst i
          have h : s = 0 := le_antisymm (w rfl) hs.1
          subst s
          exact gate.origin j hj
        cases j with
        | zero => omega
        | succ n =>
          have all := (before.complete n (by omega) _ (P n).final_mem).extract.1
          exact gate.glue n (by omega) i (by omega) s hs
            (all i (by omega) s hs (fun e => by subst i; exact hs.2))
      · apply step j hj a ⟨positive,ha.2⟩ before q safe
        apply limit_slices P W positive (gate.cl j hj)
        intro v hv i hi s hs w
        exact gate.relax j i _ ((good v hv).extract.1 i hi s hs w)
    exact fail (fun i hi s hs w => ⟨strict i hi s hs w,safe i hi s hs w⟩)

theorem Plan.tested_tubes (p : Plan P k) (gate : Gate P k G W) (step : Improves P k G W)
    (j : ℕ) (hj : j ≤ 453) : Tube P k j :=
  fun a ha => gate.test j hj a ha (p.continue_test gate step j hj a (Ioo_subset_Icc_self ha))

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.continue_test
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.tested_tubes
