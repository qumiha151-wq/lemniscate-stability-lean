import Migration.HalfTransport

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
  {i j : ℕ} {a s H b T : ℝ} {θ : ℝ → ℝ → ℝ}

/-- Reference tests over the longer window used by the Jacobi field. -/
structure Wide (P : ℕ → Panel) (k : ℕ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) : Prop where
  roots : ∀ i ≤ 453, 4 ≤ k i ∧ k i ≤ 300
  upper : ∀ i ≤ 453, ∀ s ∈ Icc 0 (P i).S, (P i).ρ s ≤ 15
  adjacent : ∀ i ≤ 453, ∀ s ∈ Icc 0 (P i).S, ∀ l ≤ 453, ∀ v ∈ Icc 0 (P l).S,
    (P i).t s ≤ (P l).t v → (P l).t v-(P i).t s ≤ 16^4 * span (k i) →
    Nearby (P l) (u l v) (k i) (k l) v

theorem Wide.scales (d : Wide P k u) : Scales P k u := by
  refine ⟨fun i hi => ⟨(by norm_num : (1:ℝ) ≤ 4).trans (d.roots i hi).1,
    (d.roots i hi).2⟩,d.upper,?_⟩
  intro i hi s hs l hl v hv le gap
  have pos : 0 < k i := lt_of_lt_of_le (by norm_num) (d.roots i hi).1
  have len : width (k i) ≤ span (k i) := by
    unfold width span
    apply pow_le_pow_left₀ (by positivity)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact d.adjacent i hi s hs l hl v hv le (gap.trans (mul_le_mul_of_nonneg_left len (by norm_num)))

theorem Plan.radius_floor (p : Plan P k)
    (hj : j ≤ 453) (ha : a ∈ Icc 0 (P j).S) (safe : Safe P j a)
    (hT : T ∈ Icc 0 ((P j).t a)) :
    period * 7 ≤ (P j).measureAt a T := by
  obtain ⟨i,hi,s,hs,w,rfl⟩ := p.cover_age hj ha hT
  have gap := safe i hi s hs w
  rw [(P i).measureAt_eq s le_rfl,sub_self] at gap
  have low := (P i).lower_launch hs (p.closed i (hi.trans hj) s hs)
  have u := mul_le_mul_of_nonneg_left (p.base i (hi.trans hj) s hs) period_pos.le
  have per : 6 < period := by unfold period; linarith only [Real.pi_gt_three]
  linarith only [u,low,per,(abs_lt.mp gap).1]

theorem History.coefficients (h : History (P j) a ((P i).t s) H b θ)
    (p : Plan P k) (d : Wide P k u) (hi : i ≤ j) (hj : j ≤ 453)
    (hs : s ∈ Icc 0 (P i).S) (ha : a ∈ Icc 0 (P j).S)
    (safe : Safe P j a) (weak : AllSlices P (Enclosure P k u) j a)
    {v : ℝ} (hv : v ∈ Icc 0 b) (short : b-v ≤ span (k i)) :
    Coefficients (k i) (θ v) := by
  have ht := p.nonneg (hi.trans hj) hs
  have win := h.window p d.upper hj ha safe ht v hv
  have o := h.order hv
  obtain ⟨l,hl,t,ht',w,e⟩ := p.cover_age hj ha (T:=(P j).remaining a θ v)
    ⟨ht.trans o.1,o.2⟩
  have snap := h.view v hv
  have gap := win.trans (mul_le_mul_of_nonneg_left short (by norm_num))
  rw [← e] at o snap gap
  have data := d.adjacent i (hi.trans hj) s hs l (hl.trans hj) t ht' o.1 gap
  obtain ⟨q,model,close,top⟩ := snap.compare (h.path.periodic v) data
    (zero_lt_one.trans_le (d.scales.roots l (hl.trans hj)).1) (weak l hl t ht' w)
  obtain ⟨hp,hu⟩ := d.scales.roots i (hi.trans hj)
  exact HeatBudget.coefficients model (h.path.smooth v) (h.path.periodic v)
    (zero_lt_one.trans_le hp) hu close top

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Wide.scales
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.radius_floor
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.History.coefficients
