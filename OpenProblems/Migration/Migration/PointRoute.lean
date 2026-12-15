import Migration.PointBand

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Panel
structure Travel (F : ℕ → AngularPiece) (k : ℕ → ℝ) (a : ℝ) : Prop where
  root : Seed.Root a
  start : (F 453).f (F 453).S = Seed.phi a
  join : ∀ i < 453, (F i).f (F i).S = (F (i+1)).f 0
  roots : ∀ i ≤ 453, 4 ≤ k i ∧ k i ≤ 263
  mesh : ∀ i ≤ 453, 1/160 ≤ (F i).S*(k i)^4 ∧ 1005/1000*(F i).S*(k i)^4 ≤ 1/4
  ratio : ∀ i < 453, 9/10*k i ≤ k (i+1) ∧ 9/10*k (i+1) ≤ k i
  mirror : ∀ i ≤ 453, ∀ s ∈ Icc 0 (F i).S, Square.MirrorCheck (k i) ((F i).f s)
  final : (∫ x in (0:ℝ)..period, Target.deviation (path F 0) x ^ 2) ≤ period * (1/800)^2

/-- Test the height using only scalar functions on the time intervals. -/
structure HeightTest (F : ℕ → AngularPiece) (r z : ℕ → ℝ → ℝ) : Prop where
  start : 5652428/10^8 ≤ z 453 (F 453).S
  join : ∀ i < 453, z (i+1) 0 ≤ z i (F i).S
  diff : ∀ i ≤ 453, ∀ s ∈ Icc 0 (F i).S, DifferentiableAt ℝ (z i) s
  rate : ∀ i ≤ 453, ∀ s ∈ Icc 0 (F i).S, (F i).S * |deriv (z i) s +
    r i s * liftRate ((F i).f s)| ≤ 8/10^7
  last : z 0 0 ≤ -(2811/1000)

namespace Travel
variable {F : ℕ → AngularPiece} {r z : ℕ → ℝ → ℝ} {k : ℕ → ℝ} {a : ℝ}
    (h : Travel F k a) (w : ScaleTest F r) (u : HeightTest F r z)
include h

theorem cap : BillCap (path F) k := fun i hi => (h.mesh i hi).2

include w u

theorem probe : Probe F z := by
  refine ⟨u.start,u.join,u.diff,?_,u.last⟩
  intro i hi s hs
  let X := (F i).radius (input F i) s
  let V := liftRate ((F i).f s)
  let d := deriv (z i) s
  have l := (h.roots i hi).1
  have p : 0 < k i := by linarith only [l]
  have b : |V| ≤ 16*(k i)^3 := liftRate_bound (h.mirror i hi s hs) p
  have g : |(X-r i s)*V| ≤ (2/10^7)*(16*(k i)^3) := by
    rw [abs_mul]
    exact mul_le_mul (w.actual hi hs) b (abs_nonneg _) (by norm_num)
  have m : (F i).S*(16*(k i)^3) ≤ 1 := by
    have n := mul_pos (F i).size (pow_pos p 3)
    linarith only [mul_le_mul_of_nonneg_right l n.le,(h.mesh i hi).2,n]
  have v : (F i).S*|d+r i s*V| ≤ 8/10^7 := u.rate i hi s hs
  change (F i).S * |d+X*V| ≤ _
  rw [show d+X*V = d+r i s*V+(X-r i s)*V by ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..) (F i).size.le).trans
  linarith only [v,mul_le_mul_of_nonneg_left g (F i).size.le,m]

theorem reference (e : Errors F k) : Reference F k a := by
  refine ⟨h.root,h.start,h.join,h.roots,h.mesh,h.ratio,
    fun _ hi _ hs => w.admitted hi hs,h.mirror,w.arrives,?_,h.final⟩
  exact (h.probe w u).terminal e h.cap h.join (fun _ hi _ hs => (w.admitted hi hs).2)

theorem crossing (e : Errors F k) :
    ∃ T, 0 < T ∧ ∃ B A, Seed.Orbit a B A ∧
      (∀ x, 1/100 ≤ (B.position 0 x).im) ∧ ∀ x, (B.position T x).im < -(1/1000) :=
  (h.reference w u e).crossing e

end Travel

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Travel.cap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Travel.probe
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Travel.reference
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Travel.crossing
