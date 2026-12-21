import Migration.Carrier.HorizontalPlacement

/-! # Pure normal motion on a compact time slab in the original curve geometry -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R : ℝ}
variable {F : ℝ → ℝ → ℂ} {P Q : (ℝ → ℂ) → ℝ → ℝ}

def freeSpeed (X : ℝ → ℂ) (x : ℝ) := -Flow.force X x

def NormalLaw (P : (ℝ → ℂ) → ℝ → ℝ) (R : ℝ) (F : ℝ → ℝ → ℂ) :=
  ∀ t ∈ Ioo 0 R, ∀ x, HasDerivAt (fun s => F s x) (P (F t) x • Flow.normal (F t) x) t

structure Evolution (P : (ℝ → ℂ) → ℝ → ℝ) (R : ℝ) (F : ℝ → ℝ → ℂ) : Prop where
  pos : 0 < R
  smooth : ContDiffOn ℝ ∞ (Function.uncurry F) (strip R)
  per : ∀ t ∈ Icc 0 R, Function.Periodic (F t) (2*π)
  regular : ∀ t ∈ Icc 0 R, ∀ x, deriv (F t) x ≠ 0
  law : NormalLaw P R F

theorem Evolution.slab (h : Evolution P R F) : Slab R F :=
  ⟨h.pos,h.smooth.of_le (by decide),h.per,h.regular,
    fun _ i => trace h.smooth (Ioo_subset_Icc_self i)⟩

def Evolution.interior (h : Evolution P R F) : Flow.SmoothPeriodicImmersion (Ioo 0 R) where
  time_open := isOpen_Ioo
  period := 2*π
  period_pos := period_pos
  position := F
  joint_smooth := h.smooth.mono (prod_mono Ioo_subset_Icc_self (Subset.refl _))
  periodic := fun _ t => h.per _ (Ioo_subset_Icc_self t)
  immersion := fun _ t => h.regular _ (Ioo_subset_Icc_self t)

theorem Evolution.velocity (h : Evolution P R F) {t : ℝ} (j : t ∈ Ioo 0 R) (x : ℝ) :
    h.interior.velocity t x = P (F t) x • Flow.normal (F t) x := (h.law t j x).deriv

def shifted (s : ℝ) (F : ℝ → ℝ → ℂ) (t : ℝ) := F (s+t)

theorem NormalLaw.drop (h : NormalLaw P R F) {s : ℝ} (i : 0 ≤ s) :
    NormalLaw P (R-s) (shifted s F) := by
  intro t k x
  have m : s+t ∈ Ioo 0 R := ⟨add_pos_of_nonneg_of_pos i k.1,by linarith [k.2]⟩
  have j := (h _ m x).scomp t ((hasDerivAt_id' t).const_add s)
  rw [one_smul] at j
  exact j

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Evolution.velocity
#print axioms MigrationGeometry.Carrier.Gap.NormalLaw.drop
