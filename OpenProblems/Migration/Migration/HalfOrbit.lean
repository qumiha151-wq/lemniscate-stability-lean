import Migration.HalfRestart
import Migration.HalfWide

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
  {i j : ℕ} {a s H b T M : ℝ} {θ : ℝ → ℝ → ℝ}

/-- Physical L² energy in a uniform unit of length. -/
def MassCap (D : Panel) (a T c M : ℝ) : Prop :=
  ∀ t ∈ Icc 0 (D.t a-T), Evolution.mass D.run.B c a t ≤ period * 7 * M^2

theorem History.mass_cap (h : History (P j) a T H b θ) (p : Plan P k)
    (hj : j ≤ 453) (ha : a ∈ Icc 0 (P j).S) (safe : Safe P j a)
    (ht : 0 ≤ T) {c : ℝ} (en : MassCap (P j) a T c M) {v : ℝ} (hv : v ∈ Icc 0 b) :
    Evolution.mass (P j).run.B c a (runTime ((P j).run.r a) θ v) ≤
      period * radiusFromPhase ((P j).run.r a) θ v * M^2 := by
  have o := h.order hv
  have low := p.radius_floor hj ha safe (T:=(P j).remaining a θ v) ⟨ht.trans o.1,o.2⟩
  rw [(h.view v hv).measure] at low
  apply le_trans _ (mul_le_mul_of_nonneg_right low (sq_nonneg M))
  apply en
  unfold remaining at o
  exact ⟨by linarith only [o.2],by linarith only [o.1]⟩

def effective (r t : ℝ) : ℝ := min (t/16^4) (span r)

/-- A uniform physical window, also valid if the orbit has just begun. -/
theorem History.response_bound (h : History (P j) a ((P i).t s) H b θ)
    (p : Plan P k) (d : Wide P k u) (hi : i ≤ j) (hj : j ≤ 453)
    (hs : s ∈ Icc 0 (P i).S) (ha : a ∈ Icc 0 (P j).S)
    (safe : Safe P j a) (weak : AllSlices P (Enclosure P k u) j a)
    (age : (P i).t s < (P j).t a) (mp : 0 ≤ M)
    {c : ℝ} (en : MassCap (P j) a ((P i).t s) c M) (x : ℝ) :
    let t := (P j).t a - (P i).t s
    let Z := response (P j).run.B c a t
    |Z x| * eighth (effective (k i) t) ≤ 2*M ∧
    |iteratedDeriv 2 Z x| * eighth (effective (k i) t)^5 ≤ 2*M := by
  let t := (P j).t a - (P i).t s
  have ht : 0 < t := sub_pos.mpr age
  have nonneg := p.nonneg (hi.trans hj) hs
  have zero : (0:ℝ) ∈ Icc 0 b := ⟨le_rfl,h.end_mem.1⟩
  have time := h.window p d.upper hj ha safe nonneg 0 zero
  rw [remaining,runTime_zero,sub_zero,sub_zero] at time
  let l := b-effective (k i) t
  have len : b-l = effective (k i) t := sub_sub_cancel _ _
  have low : 0 ≤ l := sub_nonneg.mpr ((min_le_left _ _).trans
    ((div_le_iff₀ (by norm_num : (0:ℝ)<16^4)).mpr (by rw [mul_comm]; exact time)))
  have k4 := (d.roots i (hi.trans hj)).1
  have kp : 0 < k i := by linarith
  have lt : l < b := sub_lt_self _ (lt_min (by positivity) (span_pos kp))
  have short : b-l ≤ span (k i) := len.trans_le (min_le_right _ _)
  have bp := h.end_mem
  have pos := (P j).run.data.pos a
  have eq : runTime ((P j).run.r a) θ b = t := by
    have e := h.reach
    unfold remaining at e
    unfold t
    linarith only [e]
  have cap := jacobi_window (s:=a) (P j).run.flows.toEvolution pos ((low.trans_lt lt).trans_le bp.2)
    h.path h.launch c low lt bp.2 mp (by linarith : 3 ≤ k i) short
    (fun v hv => h.mass_cap p hj ha safe nonneg en ⟨low.trans hv.1.le,hv.2⟩)
    (fun v hv => h.coefficients p d hi hj hs ha safe weak ⟨low.trans hv.1.le,hv.2.le⟩
      ((sub_le_sub_left hv.1.le b).trans short)) x
  dsimp only at cap
  rw [len,eq] at cap
  exact cap

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.History.mass_cap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.History.response_bound
