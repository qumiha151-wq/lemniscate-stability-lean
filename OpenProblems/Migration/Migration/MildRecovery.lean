import Migration.MildBound
import Migration.MildHistory

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
  {i j : ℕ} {a s H b : ℝ} {θ : ℝ → ℝ → ℝ}

/-- Only bounds for the reference path enter these hypotheses. -/
structure Scales (P : ℕ → Panel) (k : ℕ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) : Prop where
  roots : ∀ i ≤ 453, 1 ≤ k i ∧ k i ≤ 300
  upper : ∀ i ≤ 453, ∀ s ∈ Icc 0 (P i).S, (P i).ρ s ≤ 15
  near : Neighbors P k u

theorem History.recover (h : History (P j) a ((P i).t s) H b θ)
    (p : Plan P k) (d : Scales P k u) (hi : i ≤ j) (hj : j ≤ 453)
    (hs : s ∈ Icc 0 (P i).S) (ha : a ∈ Icc 0 (P j).S)
    (safe : Safe P j a) (weak : AllSlices P (Enclosure P k u) j a) (x : ℝ) :
    |iteratedDeriv 3 (θ b) x| ≤ 59/10*(k i)^3 := by
  have ht := p.nonneg (hi.trans hj) hs
  have win := h.window p d.upper hj ha safe ht
  obtain ⟨low,up⟩ := d.roots i (hi.trans hj)
  have pos : 0 < k i := zero_lt_one.trans_le low
  have early (z : b ≤ width (k i)) (y : ℝ) :
      |iteratedDeriv 3 (θ 0) y| ≤ 3*(k i)^3 := by
    have hh : (0:ℝ) ∈ Icc 0 b := ⟨le_rfl,h.end_mem.1⟩
    have o := (h.order hh).1
    have q := win 0 hh
    rw [remaining,runTime_zero,sub_zero] at o
    rw [remaining,runTime_zero,sub_zero,sub_zero] at q
    rw [h.launch]
    exact (d.near i (hi.trans hj) s hs j hj a ha o
      (q.trans (mul_le_mul_of_nonneg_left z (by norm_num)))).start y
  have recent (v : ℝ) (hv : v ∈ Icc 0 b) (short : b-v ≤ width (k i)) :
      ∃ q, Template (k i) q ∧
        (∀ y, |iteratedDeriv 1 (θ v) y - iteratedDeriv 1 q y| ≤ k i/40000) ∧
        (∀ y, |iteratedDeriv 3 (θ v) y| ≤ 12*(k i)^3) := by
    have o := h.order hv
    obtain ⟨l,hl,t,ht',w,e⟩ := p.cover_age hj ha (T:=(P j).remaining a θ v)
      ⟨ht.trans o.1,o.2⟩
    have snap := h.view v hv
    have gap := (win v hv).trans (mul_le_mul_of_nonneg_left short (by norm_num))
    rw [← e] at o snap gap
    have localData := d.near i (hi.trans hj) s hs l (hl.trans hj) t ht' o.1 gap
    exact snap.compare (h.path.periodic v) localData
      (zero_lt_one.trans_le (d.roots l (hl.trans hj)).1) (weak l hl t ht' w)
  apply phase_cap h.path h.end_mem low early _ _ x
  · intro v hv z
    obtain ⟨q,t,gap,_⟩ := recent v hv z
    exact ⟨q,t.smooth,t.per,gap,t.raw pos⟩
  · intro v hv z
    obtain ⟨q,t,gap,top⟩ := recent v hv z
    exact t.force (h.path.smooth v) (h.path.periodic v) pos up gap top

theorem Plan.second_cap (p : Plan P k) (d : Scales P k u) (hi : i ≤ j) (hj : j ≤ 453)
    (hs : s ∈ Icc 0 (P i).S) (ha : a ∈ Icc 0 (P j).S) (w : i = j → s ≤ a)
    (safe : Safe P j a) (weak : AllSlices P (Enclosure P k u) j a) (x : ℝ) :
    |((P j).factorAt a ((P i).t s) (k i))^3 *
      curvatureSecond ((P j).atCountdown a ((P i).t s)) x| ≤ 59/10 := by
  obtain ⟨H,b,θ,h⟩ := native_history (p.age_le hi hj hs ha w)
  have endView := h.view b ⟨h.end_mem.1,le_rfl⟩
  rw [h.reach] at endView
  have pos := zero_lt_one.trans_le (d.roots i (hi.trans hj)).1
  rw [endView.second,abs_div,abs_of_pos (pow_pos pos 3),div_le_iff₀ (pow_pos pos 3)]
  exact h.recover p d hi hj hs ha safe weak x

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.History.recover
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.second_cap
