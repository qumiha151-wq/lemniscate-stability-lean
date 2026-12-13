import Migration.ContinuationExtend
import Migration.ContinuationUnion

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open GeometricRate

private structure Segment where
  len : ℝ
  angle : ℝ → ℝ → ℝ
  pos : 0 < len
  path : PhasePath len angle

/-- One physical evolution on all finite horizons. The specified initial
segment survives with its own clock and spatial derivative formula. -/
theorem PhasePath.global_motion {h : ℝ} {θ : ℝ → ℝ → ℝ}
    (p : PhasePath h θ) (hh : 0 < h)
    {γ : ℝ → ℂ} (perγ : Function.Periodic γ period)
    {r : ℝ} (hr : 0<r) (vel : ∀ s, HasDerivAt γ ((r:ℂ)*direction (θ 0 s)) s) :
    ∃ X A c, (∀ T : ℝ, 0 < T → ElasticSlab γ T X A) ∧ NativeClock r h θ c ∧
      ∀ t ∈ Icc 0 (runTime r θ h), ∀ x,
        HasDerivAt (X t) (density (radiusFromPhase r θ) θ (c t) x) x := by
  let start : Segment := ⟨h,θ,hh,p⟩
  let W := {s : Segment // s.angle 0 = θ 0}
  let first : W := ⟨start,rfl⟩
  have cl : ClosedAngle r (θ 0) := by
    simpa only [ClosedAngle,density,metric_launch] using p.closed_start perγ vel
  have nextSeg (n : ℕ) (s : W) : ∃ u : W, s.val.len ≤ u.val.len ∧
      (∀ t ∈ Icc 0 s.val.len, u.val.angle t = s.val.angle t) ∧
      (n:ℝ)+1 ≤ runTime r u.val.angle u.val.len := by
    have c : ClosedAngle r (s.val.angle 0) := s.property.symm ▸ cl
    obtain ⟨k,χ,hk,q,eq,reach⟩ := s.val.path.extend s.val.pos hr c
      (show 0 < (n:ℝ)+1 by positivity)
    exact ⟨⟨⟨k,χ,s.val.pos.trans_le hk,q⟩,(eq 0 ⟨le_rfl,s.val.pos.le⟩).trans s.property⟩,
      hk,eq,reach⟩
  choose step hs using nextSeg
  let seq : ℕ → W := Nat.rec first step
  let H (n : ℕ) := (seq n).val.len
  let f (n : ℕ) := (seq n).val.angle
  have mono : Monotone H := monotone_nat_of_le_succ fun n => (hs n (seq n)).1
  have nest (n m : ℕ) (le : n ≤ m) : ∀ t ∈ Icc 0 (H n), f m t = f n t := by
    induction m,le using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hnm ih =>
      intro t ht
      exact ((hs m (seq m)).2.1 t ⟨ht.1,ht.2.trans (mono hnm)⟩).trans (ih t ht)
  have unbounded (T : ℝ) : ∃ n, T < runTime r (f n) (H n) := by
    obtain ⟨n,hn⟩ := exists_nat_gt T
    exact ⟨n+1,lt_of_lt_of_le (lt_trans hn (lt_add_one _)) (hs n (seq n)).2.2⟩
  exact phase_union (h:=H) (θ:=f) perγ hr vel (fun n => (seq n).val.pos)
    (fun n => (seq n).val.path) nest unbounded

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.global_motion
