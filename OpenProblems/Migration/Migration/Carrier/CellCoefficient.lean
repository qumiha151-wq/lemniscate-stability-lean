import Migration.Carrier.UniformSlab

/-! # A four-variable coefficient on the step, fast phase, slow time and slow phase -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ : ℝ}

abbrev CellPoint := ℝ × ℝ × ℝ × ℝ

def cell : Set ℝ := Icc 0 (2*π)
def box (J : Set ℝ) : Set (ℝ × ℝ × ℝ) := cell ×ˢ J ×ˢ cell
def slab (J : Set ℝ) (δ : ℝ) := Icc (-δ) δ ×ˢ box J

def sample (Y : ℝ → ℝ → ℂ) (p : CellPoint) := state Y p.1 p.2.1 p.2.2

def factor (Y : ℝ → ℝ → ℂ) (p : CellPoint) := (sample Y p).value p.1

def profile (Y : ℝ → ℝ → ℂ) (p : CellPoint) := (sample Y p).coefficient p.1 p.2.1

structure RegularOn (Y : ℝ → ℝ → ℂ) (J : Set ℝ) : Prop where
  smooth : ∀ t ∈ J, ∀ a, ContDiffAt ℝ ∞ (Function.uncurry Y) (t,a)
  regular : ∀ t ∈ J, ∀ a, da Y t a ≠ 0

variable {p : CellPoint} (d : RegularOn Y J) (h : p.2.2.1 ∈ J)
include d h

theorem RegularOn.sample_smooth : Scale.Smooth (Modulation.sample Y) p :=
  state_smooth (r := fun w : CellPoint => w.2.2) (e := Prod.fst) (x := fun w => w.2.1)
    (d.smooth _ h _) (d.regular _ h _) contDiffAt_snd.snd contDiffAt_fst contDiffAt_snd.fst

theorem RegularOn.factor_smooth : ContDiffAt ℝ ∞ (Modulation.factor Y) p :=
  (d.sample_smooth h).value contDiffAt_fst

theorem RegularOn.profile_smooth (u : factor Y p ≠ 0) : ContDiffAt ℝ ∞ (Modulation.profile Y) p :=
  (d.sample_smooth h).coefficient contDiffAt_fst u (d.regular _ h _) contDiffAt_snd.fst

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.RegularOn.sample_smooth
#print axioms MigrationGeometry.Carrier.Modulation.RegularOn.factor_smooth
#print axioms MigrationGeometry.Carrier.Modulation.RegularOn.profile_smooth
