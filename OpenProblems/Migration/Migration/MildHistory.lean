import Migration.MildSnapshot

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Native phase time runs forward while the panel clock counts down. -/
def remaining (D : Panel) (a : ℝ) (θ : ℝ → ℝ → ℝ) (v : ℝ) : ℝ :=
  D.t a - runTime (D.run.r a) θ v

structure History (D : Panel) (a T H b : ℝ) (θ : ℝ → ℝ → ℝ) : Prop where
  path : PhasePath H θ
  end_mem : b ∈ Icc 0 H
  launch : θ 0 = D.initialPhase a
  reach : D.remaining a θ b = T
  view : ∀ v ∈ Icc 0 b, View D a (D.remaining a θ v) (radiusFromPhase (D.run.r a) θ v) (θ v)

variable {D : Panel} {a T H b : ℝ} {θ : ℝ → ℝ → ℝ}

theorem native_history (ht : T ≤ D.t a) : ∃ H b θ, History D a T H b θ := by
  obtain ⟨H,θ,b,_,p,ini,hb,reach,orbit⟩ := D.observe_native_start a (sub_nonneg.mpr ht)
  refine ⟨H,b,θ,p,hb,ini,by rw [remaining,reach,sub_sub_cancel],?_⟩
  intro v hv
  have nonneg : 0 ≤ runTime (D.run.r a) θ v :=
    (runTime_zero _ _).symm.trans_le (p.clock_mono _ hv.1)
  have eq : D.atCountdown a (D.remaining a θ v) = D.orbit a (runTime (D.run.r a) θ v) := by
    rw [atCountdown,remaining,sub_sub_cancel,max_eq_left nonneg]
  obtain ⟨s,c,d⟩ := orbit v hv
  exact ⟨metric_positive (D.run.data.pos a) θ v,eq.symm ▸ s,eq.symm ▸ c,eq.symm ▸ d⟩

theorem History.order (h : History D a T H b θ) {v : ℝ} (hv : v ∈ Icc 0 b) :
    D.remaining a θ v ∈ Icc T (D.t a) := by
  have rt := h.reach
  unfold remaining at rt ⊢
  have nn : 0 ≤ runTime (D.run.r a) θ v :=
    (runTime_zero _ _).symm.trans_le (h.path.clock_mono _ hv.1)
  exact ⟨rt.symm.trans_le (sub_le_sub_left (h.path.clock_mono _ hv.2) _),sub_le_self _ nn⟩

variable {P : ℕ → Panel} {k : ℕ → ℝ} {j : ℕ}

theorem History.window (h : History (P j) a T H b θ)
    (p : Plan P k) (upper : ∀ i ≤ 453, ∀ s ∈ Icc 0 (P i).S, (P i).ρ s ≤ 15)
    (hj : j ≤ 453) (ha : a ∈ Icc 0 (P j).S) (safe : Safe P j a) (ht : 0 ≤ T)
    (v : ℝ) (hv : v ∈ Icc 0 b) :
    (P j).remaining a θ v - T ≤ 16^4 * (b-v) := by
  have rad (s : ℝ) (hs : s ∈ Icc 0 b) : radiusFromPhase ((P j).run.r a) θ s ≤ 16 := by
    have u := h.order hs
    have top := p.radius_cap upper hj ha safe (T:=(P j).remaining a θ s) ⟨ht.trans u.1,u.2⟩
    rw [(h.view s hs).measure] at top
    exact le_of_mul_le_mul_left top period_pos
  rw [← h.reach,remaining,remaining,sub_sub_sub_cancel_left]
  exact clock_gap h.path ((P j).run.data.pos a) rad v hv

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.native_history
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.History.order
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.History.window
