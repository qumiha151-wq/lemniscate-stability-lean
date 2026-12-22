import Migration.Carrier.Macro.DualField

/-! # A criterion ruling out every annihilating functional -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution

variable {a b : ℝ} {A : Slot → Slot → Paths a b}
  {w v : Slot → Paths a b} {t : ℝ} (l : a ≤ b)

variable {W : Slot → Form a b}

theorem Represents.zero (s : Represents l W w) (z : w = 0) : W = 0 := by
  funext i
  apply ContinuousLinearMap.ext
  intro f
  rw [s i f,z,Pi.zero_apply,map_zero]
  rfl

/-- The estimate on the two adjoint errors will be verified by Fourier
multiplication for the differential operator. -/
def Controlled (l : a ≤ b) (A : Slot → Slot → Paths a b)
    (c : ℝ × ℝ → ℝ) (i j : ℝ) :=
  ∀ {w : Slot → Paths a b} (p : Terminal l A w) (s : Spatial w) (q : Spatial (adj A w)),
    ∃ K : ℝ, ∀ t ∈ Ioo a b, ∀ r,
      ‖(dualField l p s q false).err i (Function.curry c) t r‖ +
      ‖(dualField l p s q true).err j (Function.curry c) t r‖ ≤
      K*(‖field l w false t r‖+‖field l (dxPath w) false t r‖+
        ‖field l w true t r‖+‖field l (dxPath w) true t r‖)

theorem erase_zero {c : ℝ × ℝ → ℝ} {d i j : ℝ} (h : a < b) (r : Rate c a b d)
    (u : i^2=1) (v : j^2=1) (ca : Coefficients A) (g : Controlled h.le A c i j)
    (e : Erases h.le A W) (m : Decays fun i => ‖W i‖) : W = 0 := by
  obtain ⟨w,y,p,s,q⟩ := regular_adjoint h e ca m
  obtain ⟨K,z⟩ := g p s q
  apply y.zero h.le
  apply s.unique h.le
  intro f t ht x
  have a0 := adjoint_unique (f:=dualField h.le p s q false) (g:=dualField h.le p s q true)
    r u v z ht x
  cases f
  · exact a0.1
  exact a0.2

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.erase_zero
