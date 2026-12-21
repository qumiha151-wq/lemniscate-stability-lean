import Migration.Carrier.TimeRegularity

/-! # Kinematic data for an immersed cell, with unrestricted tangential speed -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable {U : ℝ → Slice} {X Y : ℝ → ℝ → ℝ} {P t s : ℝ}

structure Motion (U : ℝ → Slice) (P : ℝ) (X Y : ℝ → ℝ → ℝ) : Prop where
  pos : 0 < P
  track : ∀ t ≥ 0, (U t).Track P (X t) (Y t)
  rx : Regular X
  ry : Regular Y
  rs : Regular (fun t => (U t).σ)
  rt : Regular (fun t => (U t).θ)
  rk : Regular (fun t => (U t).k)

def normalSpeed (U : ℝ → Slice) (X Y : ℝ → ℝ → ℝ) (t s : ℝ) :=
  -sin ((U t).θ s) * velocity X t s + cos ((U t).θ s) * velocity Y t s

def free (U : ℝ → Slice) (X Y : ℝ → ℝ → ℝ) :=
  ∀ t > 0, ∀ s, normalSpeed U X Y t s = -(U t).force s

theorem Motion.corrected (m : Motion U P X Y) (A : Slice) :
    Regular (fun t => A.corrected P (U t) (X t) (Y t)) := by
  have cx : Continuous A.sx := continuous_iff_continuousAt.mpr fun s => (A.sx_d s).continuousAt
  have cy : Continuous A.sy := continuous_iff_continuousAt.mpr fun s => (A.sy_d s).continuousAt
  have i := Regular.spatial (continuous_const (y := P/(2*π)))
  have w := Regular.spatial (A.cs.mul A.cf)
  have a := m.rs.mul m.rt.cos
  have b := m.rs.mul m.rt.sin
  have h := (Regular.spatial cx).mul (a.sub i)
  have j := (Regular.spatial cy).mul b
  have e := ((Regular.spatial (A.cs.mul A.cp)).mul m.rt).add
    ((Regular.spatial A.ck).mul (m.rs.mul m.rk))
  have c := Regular.spatial (Real.continuous_cos.comp A.ct)
  have u := Regular.spatial (Real.continuous_sin.comp A.ct).neg
  have v := (u.mul (m.rx.sub (i.mul (Regular.spatial continuous_id)))).add (c.mul m.ry)
  exact (((((m.rs.mul m.rk.square).half).add h).add j).sub e).add (w.mul v)

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.Motion.corrected
