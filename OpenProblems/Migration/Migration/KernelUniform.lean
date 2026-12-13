import Migration.KernelBand
import Migration.KernelGate
import Migration.KernelModel

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace Panel

open Evolution HeightWeight

variable (P : ℕ → Panel) (k : ℕ → ℝ) (u : ℕ → ℝ → ℝ → ℝ)

abbrev Interior := Band P k u 50000 6 (· < ·)
abbrev Enclosure := Band P k u 50000 6 (· ≤ ·)

/-- Identical thresholds on all panels, including the last 22. -/
structure UniformData : Prop where
  joint : ∀ i ≤ 453, Continuous (Function.uncurry (u i))
  rows : ∀ i ≤ 453, ∀ s ∈ Ioo 0 (P i).S, Nonempty (Square.Uniform (k i) (u i s))
  start : ∀ j ≤ 453, Interior P k u j j (0,0)

variable {P k u}

theorem UniformData.gate (m : UniformData P k u) (p : Plan P k) (pos : ∀ i ≤ 453, 0 < k i) :
    Gate P k (Interior P k u) (Enclosure P k u) := by
  refine ⟨fun j hj i hi => open_align _ (deviation_cont P k _ _ (m.joint i (hi.trans hj)) j),
    fun j hj i hi => closed_align _ (deviation_cont P k _ _ (m.joint i (hi.trans hj)) j),
    fun _ _ z => band_relax z,m.start,
    fun j hj _ _ _ _ => band_seam (p.joins j hj),?_⟩
  intro j hj a ha guard
  obtain ⟨shape,safe⟩ := guard.extract
  have near := p.within hj ha safe
  have one (i : ℕ) (hi : i ≤ j) (s : ℝ) (hs : s ∈ Ioo 0 (P i).S) (w : i = j → s < a) :
      Controls ((P j).orbit a ((P j).t a - (P i).t s)) (rate (k i) / (P i).ρ s ^ 4) := by
    have t := p.age hi hj hs ha w
    let Y := (P j).orbit a ((P j).t a - (P i).t s)
    let σ := moment 0 Y / (period * k i)
    obtain ⟨sm,reg,per,un⟩ := (P j).orbit_regular_all a (sub_pos.mpr t)
    obtain ⟨r⟩ := m.rows i (hi.trans hj) s hs
    obtain ⟨θ,_,atθ⟩ := shape i hi s (Ioo_subset_Icc_self hs) (fun e => (w e).le)
    have pu : Function.Periodic (u i s) period := r.name ▸ r.u.per
    obtain ⟨p₁,p₂⟩ := profile_periodic sm reg per pu σ θ
    have both (x : ℝ) (hx : x ∈ Icc 0 period) :
        50000 * |σ * curvature Y x - u i s (x+θ)| < 1 ∧ |σ^3 * curvatureSecond Y x| / 6 < 1 := by
      have e := atθ x hx
      simp only [deviation, (P j).measureAt_eq a t.le, max_eq_left (sub_nonneg.mpr t.le)] at e
      exact max_lt_iff.mp e
    have rp := (P i).hr s (Ioo_subset_Icc_self hs)
    apply r.controls θ sm reg per un (pos i (hi.trans hj)) rp
    · exact (mul_le_mul_of_nonneg_left (by norm_num) (mul_pos period_pos rp).le).trans
        (near i hi s hs w).1
    · refine circle_bound _ p₁ ?_
      intro y hy
      linarith only [(both y hy).1]
    · refine circle_bound _ p₂ ?_
      intro y hy
      linarith only [(both y hy).2]
  constructor
  · intro s hs
    exact one j le_rfl s ⟨hs.1,hs.2.trans ha.2⟩ (fun _ => hs.2)
  · intro i hi s hs
    exact one i hi.le s hs (fun e => False.elim (hi.ne e))

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.UniformData.gate
