import PenalizedMigration.Carrier.HalfPlaneTest

/-! # Small terminal intrusion alone gives one common strict margin -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap.Penalty
open Repeat RestartDuhamel.Charge
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R Γ γ : ℝ} {F : ℝ → ℝ → ℂ}

/-- A scalar terminal criterion, requiring only one measurement per solution. -/
def Probe (R : ℝ) (X : ℝ → ℂ) (v : ℂ) (H a : ℝ) :=
  ∀ᶠ γ : ℝ in 𝓝[≥] 0, ∃ G : ℝ → ℝ → ℂ,
    Physical R γ G ∧ G 0 = X ∧ test v H (G R) < a^2

theorem probe_local {H : ℝ} (u : ‖v‖ = 1) (e : Embedded X) (p : 0 < a)
    (s : top v X < r) (t : r + B * length X + a ≤ H - a)
    (h : Probe R X v H a) : Local R v r B a X := by
  filter_upwards [h] with γ j
  obtain ⟨G,d,b,k⟩ := j
  obtain ⟨l,f,m⟩ := d.slices _ (right_mem_Icc.mpr d.pos.le)
  have g : ContDiff ℝ 1 (G R) := f.of_le (by decide)
  exact ⟨G,d,b,u,e,f.continuous,s,t.trans_lt (half_plane u l g (length_pos g m) p k)⟩

theorem probe_crossing {H : ℝ} (u : ‖v‖ = 1) (e : Embedded X) (p : 0 < a)
    (s : top v X + B * length X + 2*a < H)
    (h : Probe R X v H a) (b : 0 ≤ B) (g : 0 ≤ Γ) : Crossing Γ B := by
  let r := H - B*length X - 2*a
  exact (probe_local (r := r) u e p (by unfold r; linarith)
    (by unfold r; linarith) h).crossing p b g

theorem area_zero {H : ℝ} (c : Continuous Y) (s : H ≤ bottom v Y) : area v H Y = 0 := by
  have j : EqOn (fun x => depth v H Y x * ‖deriv Y x‖) (fun _ => 0) (uIcc 0 (2*π)) := by
    rw [uIcc_of_le period_pos.le]
    intro x i
    have b := s.trans ((has_bottom v c).2 x i)
    change depth v H Y x * ‖deriv Y x‖ = 0
    rw [depth,ramp,max_eq_right (sub_nonpos.mpr b),zero_mul]
  rw [area,prim,intervalIntegral.integral_congr j]
  simp

end Gap.Penalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Penalty.probe_local
#print axioms MigrationGeometry.Carrier.Gap.Penalty.probe_crossing
