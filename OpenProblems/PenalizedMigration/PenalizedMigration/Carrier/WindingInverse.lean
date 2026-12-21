import PenalizedMigration.Carrier.WindingSystem

/-! # Smooth dependence in a prescribed winding class on the whole given time slab -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h} {m : ℝ} {z w : State h} {d : Launch}

theorem zero_model (z : State h) : model 0 z = Charge.system z := by
  have b : bias h 0 = 0 := by
    change heatLinear h ((0:ℝ) • unitData) = 0
    rw [zero_smul,map_zero]
  simp only [model,drive,unforced,scalar,loss,correction,strain,squareK,slope,b,add_zero]
  rfl

/- The inverse theorem for a smooth instantaneous law applies on any fixed
slab supporting one solution. The slope parameter stays fixed. -/
def Solution (hh : 0<h) (m : ℝ) (d : Launch) (z : State h) : Prop :=
  residual hh (model m) z = source h d

def Feasible (hh : 0<h) (m : ℝ) (d : Launch) : Prop := ∃ z, Solution hh m d z

def branch (hh : 0<h) (m : ℝ) (d : Launch) : State h :=
  Function.invFun (residual hh (model m)) (source h d)

theorem Solution.unique (p : Solution hh m d z) (q : Solution hh m d w) : z = w :=
  (model_instant h m).injective hh (model_smooth h m) (p.trans q.symm)

theorem Solution.eq (p : Solution hh m d z) : branch hh m d = z := by
  unfold branch
  rw [←(show residual hh (model m) z = source h d from p)]
  exact Function.leftInverse_invFun ((model_instant h m).injective hh (model_smooth h m)) _

theorem Feasible.solved (p : Feasible hh m d) : Solution hh m d (branch hh m d) := by
  obtain ⟨z,r⟩ := p
  rwa [r.eq]

theorem Feasible.near (p : Feasible hh m d) :
    ContDiffAt ℝ ∞ (branch hh m) d ∧ ∀ᶠ u in 𝓝 d, Feasible hh m u := by
  obtain ⟨z,r⟩ := p
  have b := (model_instant h m).inverse hh (model_smooth h m) z
  rw [show residual hh (model m) z = source h d from r] at b
  refine ⟨b.1.comp d (source h).contDiff.contDiffAt,?_⟩
  filter_upwards [(source h).continuous.continuousAt.eventually b.2] with u hu
  exact ⟨branch hh m u,hu⟩

theorem Solution.fixed (p : Solution hh m d z) :
    heat h d.1 + lift hh (drive m z) = z.1 ∧
    heat h d.2 + lift hh (scalar m z) = z.2 := by
  have eq := (sub_eq_iff_eq_add.mp (show z - integrate hh (model m z) = source h d from p)).symm
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

theorem of_fixed (hz : heat h d.1 + lift hh (drive m z) = z.1)
    (hw : heat h d.2 + lift hh (scalar m z) = z.2) : Solution hh m d z :=
  sub_eq_iff_eq_add.mpr (Prod.ext hz.symm hw.symm)

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.zero_model
#print axioms MigrationGeometry.Carrier.Winding.Solution.unique
#print axioms MigrationGeometry.Carrier.Winding.Feasible.near
#print axioms MigrationGeometry.Carrier.Winding.Solution.fixed
