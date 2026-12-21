import Migration.Carrier.ChartRows

/-! # The first-order representation reconstructs a classical solution -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {a b c d x y f g : ℝ → ℝ} {s t : ℝ}

namespace Chart
variable (j : Chart f a b x y)

def field (g : Continuous f) : Jet where
  v := v x y
  u := u b x y
  w := w a x y
  z := z a b x y
  r := r f a b x y
  dv := j.v_d
  du := j.u_d
  dw := j.w_d
  dz := j.z_d
  cr := by
    have c : Continuous (v x y) := continuous_iff_continuousAt.mpr fun s => (j.v_d s).continuousAt
    have d : Continuous (u b x y) := continuous_iff_continuousAt.mpr fun s => (j.u_d s).continuousAt
    have e : Continuous (w a x y) := continuous_iff_continuousAt.mpr fun s => (j.w_d s).continuousAt
    exact (g.sub (continuous_const.mul (((k_cont.pow 2).mul e).add
      (((continuous_const.mul k_cont).mul p_cont).mul d)))).sub
      (((continuous_const.mul (p_cont.pow 2)).sub ((k_cont.pow 4).div_const _)).mul c)

theorem solve (g : Continuous f) (s : ℝ) : (j.field g).J s = f s := by
  simp only [Jet.J,field,r]
  ring

end Chart

theorem smooth_step {n : ℕ} (i : ∀ s, HasDerivAt f (g s) s) (c : ContDiff ℝ n g) :
    ContDiff ℝ ((n+1:ℕ) : ℕ∞ω) f := by
  rw [Nat.cast_succ,contDiff_succ_iff_deriv,show deriv f = g from funext (fun s => (i s).deriv)]
  exact ⟨fun s => (i s).differentiableAt,by simp,c⟩

theorem Jet.c4 (V : Jet) : ContDiff ℝ 4 V.v := by
  have c : ContDiff ℝ ((0:ℕ) : ℕ∞ω) V.r := by simpa only [Nat.cast_zero,contDiff_zero] using V.cr
  exact smooth_step V.dv (smooth_step V.du (smooth_step V.dw (smooth_step V.dz c)))

theorem chart_iff (cf : Continuous f) {u : ℝ → ℝ} :
    (∃ V : Jet, V.v = u ∧ ∀ s, V.J s = f s) ↔
      ∃ a b x y, Chart f a b x y ∧ Chart.v x y = u := by
  constructor
  · rintro ⟨V,rfl,e⟩
    exact ⟨_,_,_,_,V.chart e,funext fun s => (V.project s).symm⟩
  rintro ⟨a,b,x,y,g,rfl⟩
  exact ⟨g.field cf,rfl,g.solve cf⟩

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.c4
#print axioms MigrationGeometry.Carrier.Chart.solve
#print axioms MigrationGeometry.Carrier.chart_iff
