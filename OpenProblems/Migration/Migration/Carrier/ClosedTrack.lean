import Migration.Carrier.GlobalProfile

/-! # Closure, slow-time range and joint smoothness of the corrected approximate trajectory -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable {τ t x : ℝ} {n : ℕ}

def track (Y : ℝ → ℝ → ℂ) (e : ℝ) := motion e Y (da Y) (da (da Y))

def Follows (Y : ℝ → ℝ → ℂ) (J : Set ℝ) :=
  ∀ t ∈ J, ∀ a, dt Y t a = phaseRate (da Y t a) (da (da Y) t a)

theorem clock_pos : 0 < clockFactor :=
  div_pos (mul_pos (by norm_num) stress_pos) drift_pos

theorem physical_window {D : ℝ} (b : e ≠ 0) :
    slowTime e τ ∈ Icc (-D) 0 ↔ τ ∈ Icc (-D/(clockFactor*e^2)) 0 := by
  have v := mul_pos clock_pos (sq_pos_of_ne_zero b)
  rw [mem_Icc,mem_Icc,slowTime,div_le_iff₀ v,mul_comm τ]
  exact and_congr_right fun _ => by simpa using (mul_le_mul_iff_right₀ v (b := τ) (c := 0))

theorem Cyclic.closed (r : Cyclic Y) (hn : 0 < n) (τ : ℝ) :
    Function.Periodic (track Y (n:ℝ)⁻¹ τ) ((n:ℝ)*(2*π)) := by
  intro x
  have v : (n:ℝ) ≠ 0 := by positivity
  have l : (n:ℝ)⁻¹*(x + n*(2*π)) = (n:ℝ)⁻¹*x + 2*π := by
    rw [mul_add,inv_mul_cancel_left₀ v]
  unfold track motion placed
  rw [l,P_period.nat_mul n x,Q_period.nat_mul n x,r _ _,r.spatial _ _,r.spatial.spatial _ _]

theorem RegularOn.track_smooth (d : RegularOn Y J) (h : slowTime e τ ∈ J) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (track Y e)) (τ,x) := by
  let r := fun p : ℝ × ℝ => (slowTime e p.1,e*p.2)
  have w : ContDiffAt ℝ ∞ r (τ,x) :=
    (contDiffAt_const.mul contDiffAt_fst).prodMk (contDiffAt_const.mul contDiffAt_snd)
  have d₀ := d.smooth _ h (e*x)
  have j := d₀.comp (f := r) (τ,x) w
  have k := (da_smooth d₀).comp (f := r) (τ,x) w
  have l := (da_smooth (da_smooth d₀)).comp (f := r) (τ,x) w
  have p := P_smooth.contDiffAt.comp (τ,x) contDiffAt_snd
  have q := Q_smooth.contDiffAt.comp (τ,x) contDiffAt_snd
  exact ((contDiffAt_const.mul j).add (p.mul k)).sub ((contDiffAt_const.mul q).mul l)

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.clock_pos
#print axioms MigrationGeometry.Carrier.Modulation.physical_window
#print axioms MigrationGeometry.Carrier.Modulation.Cyclic.closed
#print axioms MigrationGeometry.Carrier.Modulation.RegularOn.track_smooth
