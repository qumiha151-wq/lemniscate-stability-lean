import Migration.WaveLoad

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave.Plane
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Inverse
variable (p : Base) (v : ℝ → ℂ) (t a b : ℝ)

def forward := anchored t (q p v)
def bend (x : ℝ) := anchored a (j p v) x * p.cosine x + anchored b (k p v) x * p.sine x
def turn (x : ℝ) := anchored b (k p v) x * p.cosine x - anchored a (j p v) x * p.sine x
def solve := p.vector (forward p v t) (bend p v a b)

variable {v}
theorem smooth_solution (sm : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (solve p v t a b) :=
  p.smooth_vector (smooth_anchored t (smooth_q p sm))
    (((smooth_anchored a (smooth_j p sm)).mul p.smoothC).add
      ((smooth_anchored b (smooth_k p sm)).mul p.smoothS))

theorem periodic_solution (sm : ContDiff ℝ ∞ v) (per : Function.Periodic v T)
    (c : compatible p v) : Function.Periodic (solve p v t a b) T := by
  have f : Function.Periodic (forward p v t) T := close (smooth_q p sm).continuous
    (qperiod p sm per c) (balanced (smooth_tangent p sm).continuous) t
  have u := yperiod p sm per c
  have vj : Function.Periodic (j p v) T := by intro z; unfold j; rw [sp p z,u z]
  have vk : Function.Periodic (k p v) T := by intro z; unfold k; rw [cp p z,u z]
  have v1 := close (smooth_j p sm).continuous vj c.2.1 a
  have v2 := close (smooth_k p sm).continuous vk c.2.2 b
  intro z
  unfold solve Base.vector bend
  rw [f z,v1 z,v2 z,sp p z,cp p z,mp p z]
  unfold T
  rw [p.periodic z]

theorem df (sm : ContDiff ℝ ∞ v) (x : ℝ) :
    HasDerivAt (forward p v t) (q p v x) x :=
  (apply_int (smooth_q p sm).continuous x).const_add t

theorem calc1 (sm : ContDiff ℝ ∞ v) (x : ℝ) :
    HasDerivAt (bend p v a b) (p.rate x * turn p v a b x) x := by
  have u : HasDerivAt (anchored a (j p v)) (j p v x) x :=
    (apply_int (smooth_j p sm).continuous x).const_add a
  have w : HasDerivAt (anchored b (k p v)) (k p v x) x :=
    (apply_int (smooth_k p sm).continuous x).const_add b
  convert (u.mul (p.dc x)).add (w.mul (p.ds x)) using 1 <;> try rfl
  unfold turn j k
  ring

theorem calc2 (sm : ContDiff ℝ ∞ v) (x : ℝ) :
    HasDerivAt (turn p v a b) (-p.rate x * bend p v a b x + y p v x) x := by
  have u : HasDerivAt (anchored a (j p v)) (j p v x) x :=
    (apply_int (smooth_j p sm).continuous x).const_add a
  have w : HasDerivAt (anchored b (k p v)) (k p v x) x :=
    (apply_int (smooth_k p sm).continuous x).const_add b
  convert (w.mul (p.dc x)).sub (u.mul (p.ds x)) using 1 <;> try rfl
  unfold bend j k
  linear_combination -y p v x * p.unit x

theorem solve_rate (sm : ContDiff ℝ ∞ v) (x : ℝ) :
    area (p.G x) (v x) =
      (2*p.δ*deriv (forward p v t) x - 4*p.δ^2*bend p v a b x)/p.M x -
      deriv (fun z => p.M z * deriv (bend p v a b) z) x := by
  have h : (fun z => p.M z * deriv (bend p v a b) z) =
      fun z => 2*p.δ * turn p v a b z := by
    ext z
    rw [(calc1 p a b sm z).deriv,Base.rate,← mul_assoc,mul_div_cancel₀ _ (p.positive z).ne']
  have l := p.pos.ne'
  have n := (p.positive x).ne'
  rw [h,((calc2 p a b sm x).const_mul (2*p.δ)).deriv,(df p t sm x).deriv]
  unfold Base.rate y normal
  field_simp
  ring

end Inverse

end MigrationGeometry.Wave.Plane
#print axioms MigrationGeometry.Wave.Plane.Inverse.solve_rate
#print axioms MigrationGeometry.Wave.Plane.Inverse.periodic_solution
