import PenalizedMigration.Carrier.RelabelDistance

/-! # Every shorter physical duration persists on a neighbourhood of the free orbit -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h}
open Parametric GeometricRate
variable {m : ℝ} {θ : ℝ → ℝ → ℝ} {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

namespace Family
variable (p : Family h m θ A M)
include p

theorem duration (r : ℝ) {T : ℝ}
    (j : T < elapsed (scaleR r (A 0) (M 0)) h) (hh : 0 < h) :
    ∀ᶠ a : ℝ in 𝓝 0, T < elapsed (scaleR r (A a) (M a)) h := by
  let u : Icc (0:ℝ) h := ⟨h,right_mem_Icc.mpr hh.le⟩
  exact ((p.elapsed_joint r).comp (continuous_id.prodMk
    (continuous_const (y:=u)))).continuousAt.eventually (lt_mem_nhds j)

theorem common (hh : 0 < h) (i : ∃ n : ℤ, m = (n:ℝ))
    {r : ℝ} (hr : 0 < r) {X : ℝ → ℂ} (f : Function.Periodic X period)
    (k : ∀ x, HasDerivAt X ((r:ℂ)*direction (θ 0 x)) x)
    {T : ℝ} (u : 0 < T) (j : T < elapsed (scaleR r (A 0) (M 0)) h)
    {ε : ℝ} (d : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝 0, ∃ F : ℝ → ℝ → ℂ, Physical T (a / r^2) F ∧ F 0 = X ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 h, elapsed (scaleR r (A 0) (M 0)) t = s →
        Gap.Near (F s) (nativeX (X 0) r θ t) ε ∧ Gap.Near (nativeX (X 0) r θ t) (F s) ε := by
  filter_upwards [p.duration r j hh,p.matching (X 0) hr d,p.parameter] with a y e m0
  have g := p.same_start r a k
  have l : Function.Periodic (Charge.plane (X 0) r (A a) (M a) 0) period := g.symm ▸ f
  obtain ⟨S,F,c,Z,q,z,w,v,b⟩ := p.physical hh i (X 0) hr a l
  have endtime := p.inverse hr q (right_mem_Icc.mpr q.pos.le)
  rw [q.finish] at endtime
  change M a 0 = a at m0
  rw [m0] at w
  have bound : T ≤ S := y.le.trans_eq endtime
  refine ⟨F,shorten w u bound,v.trans g,?_⟩
  intro s js t jt E
  have ks : s ∈ Icc 0 S := ⟨js.1,js.2.trans bound⟩
  rw [b,← p.plane_free _ _ jt]
  apply image_distance (p.plane_periodic i _ _ _ l (q.into ks))
    (by rw [← b]; exact (w.slices s ks).1) (z.onto _)
  exact fun x hx => e _ (q.into ks) _ jt x hx ((p.inverse hr q ks).trans E.symm)

end Family

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Family.common
