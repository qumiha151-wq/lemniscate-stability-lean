import Migration.Carrier.StationaryWave

/-! # Normal fields and the fourth-order Jacobi expression in arclength -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

structure Jet where
  v : ℝ → ℝ
  u : ℝ → ℝ
  w : ℝ → ℝ
  z : ℝ → ℝ
  r : ℝ → ℝ
  dv : ∀ s, HasDerivAt v (u s) s
  du : ∀ s, HasDerivAt u (w s) s
  dw : ∀ s, HasDerivAt w (z s) s
  dz : ∀ s, HasDerivAt z (r s) s
  cr : Continuous r

namespace Jet
variable (V : Jet) {a b c s t : ℝ}

theorem cv : Continuous V.v := continuous_iff_continuousAt.mpr fun s => (V.dv s).continuousAt
theorem cu : Continuous V.u := continuous_iff_continuousAt.mpr fun s => (V.du s).continuousAt
theorem cw : Continuous V.w := continuous_iff_continuousAt.mpr fun s => (V.dw s).continuousAt
theorem cz : Continuous V.z := continuous_iff_continuousAt.mpr fun s => (V.dz s).continuousAt

def ofC4 {f : ℝ → ℝ} (h : ContDiff ℝ 4 f) : Jet where
  v := f
  u := iteratedDeriv 1 f
  w := iteratedDeriv 2 f
  z := iteratedDeriv 3 f
  r := iteratedDeriv 4 f
  dv s := by rw [iteratedDeriv_one]; exact (h.differentiable (by decide) s).hasDerivAt
  du s := by rw [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ (n := 1)]
             exact (h.differentiable_iteratedDeriv 1 (by decide) s).hasDerivAt
  dw s := by rw [show (3:ℕ) = 2+1 from rfl,iteratedDeriv_succ (n := 2)]
             exact (h.differentiable_iteratedDeriv 2 (by decide) s).hasDerivAt
  dz s := by rw [show (4:ℕ) = 3+1 from rfl,iteratedDeriv_succ (n := 3)]
             exact (h.differentiable_iteratedDeriv 3 (by decide) s).hasDerivAt
  cr := h.continuous_iteratedDeriv 4 (by decide)

def J (s : ℝ) :=
  V.r s + 5/2*((k s)^2 * V.w s + 2*k s*p s*V.u s) +
    (3*(p s)^2 - (k s)^4/2)*V.v s

def energy := ∫ s in (0:ℝ)..2*π, V.v s * V.J s

def jump := V.u π - V.u 0

theorem cJ : Continuous V.J :=
  (V.cr.add (continuous_const.mul (((k_cont.pow 2).mul V.cw).add
     (((continuous_const.mul k_cont).mul p_cont).mul V.cu)))).add
    (((continuous_const.mul (p_cont.pow 2)).sub ((k_cont.pow 4).div_const _)).mul V.cv)

theorem periodic_d {f g : ℝ → ℝ} (d : ∀ s, HasDerivAt f (g s) s)
    (j : Function.Periodic f a) : Function.Periodic g a := by
  intro s
  have v := deriv_comp_add_const f a s
  rw [show (fun x => f (x+a)) = f from funext j,(d s).deriv,(d (s+a)).deriv] at v
  exact v.symm

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.cJ
#print axioms MigrationGeometry.Carrier.Jet.periodic_d
