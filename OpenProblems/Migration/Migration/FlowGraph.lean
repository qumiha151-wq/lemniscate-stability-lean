import Migration.FlowLaw
import Migration.WaveEdgeFields

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

/-- All spatial derivatives are classical. The moving graph has coordinates
    (cos q, y(t,q)), with no monotonicity required of the height. -/
structure Graph (c : Clock) (l : Label) where
  y : ℝ → ℝ → ℝ
  z : ℝ → ℝ → ℝ
  J : ℝ → ℝ → ℝ
  V : ℝ → ℝ → ℝ
  d : ℝ → ℝ → ℝ
  k : ℝ → ℝ → ℝ
  dy : ∀ t q, HasDerivAt (y t) (z t q) q
  dz : ∀ t q, HasDerivAt (z t) (J t q) q
  dt : ∀ t q, HasDerivAt (fun u => y u q) (V t q) t
  dd : ∀ t q, HasDerivAt (d t) (k t q) q
  mass : ∀ t q, l.m t q = d t q * (Real.sin q^2 + z t q^2)

namespace Graph
variable {c : Clock} {l : Label} (p : Graph c l) (t q : ℝ)

def X : ℂ := ⟨Real.cos q,p.y t q⟩
def R : ℂ := ⟨-Real.sin q,p.z t q⟩
def Y : ℂ := ⟨0,p.V t q⟩
def S : ℂ := ⟨-Real.cos q,p.J t q⟩
def F := p.d t q • p.R t q
def B := p.d t q ^ 2
def M := Real.sin q^2 + p.z t q^2
def L := 2*p.d t q*p.k t q
def C := l.β t q - p.L t q/2
def U := Real.sin q^2 * (p.B t q - c.α t)

theorem dx : HasDerivAt (p.X t) (p.R t q) q :=
  Wave.Plane.Tip.parts (Real.hasDerivAt_cos q) (p.dy t q)

theorem time : HasDerivAt (fun u => p.X u q) (p.Y t q) t :=
  Wave.Plane.Tip.parts (hasDerivAt_const t (Real.cos q)) (p.dt t q)

theorem dr : HasDerivAt (p.R t) (p.S t q) q :=
  Wave.Plane.Tip.parts (Real.hasDerivAt_sin q).neg (p.dz t q)

theorem df :
    HasDerivAt (p.F t) (p.d t q • p.S t q + p.k t q • p.R t q) q :=
  (p.dd t q).smul (p.dr t q)

theorem db : HasDerivAt (p.B t) (p.L t q) q := by
  convert (p.dd t q).pow 2 using 1 <;> try rfl
  unfold L
  norm_num

theorem norm : ‖p.R t q‖^2 = p.M t q := by
  rw [← Plane.sq,Plane.scal]
  simp [R,M,pow_two]

theorem speed : 0 < p.M t q := by
  have g := l.pos t q
  have nonneg : 0 ≤ p.M t q := by unfold M; positivity
  apply lt_of_le_of_ne nonneg
  intro h
  rw [p.mass] at g
  change 0 < p.d t q * p.M t q at g
  rw [← h,mul_zero] at g
  exact lt_irrefl _ g

theorem positive : 0 < p.d t q := by
  have a : 0 < p.d t q * p.M t q := by rw [M,← p.mass]; exact l.pos t q
  exact (mul_pos_iff_of_pos_right (p.speed t q)).mp a

theorem value : p.d t q = l.m t q / ‖p.R t q‖ ^ 2 := by
  rw [p.norm,eq_div_iff (p.speed t q).ne']
  exact (p.mass t q).symm

end Graph

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Graph.speed
#print axioms MigrationGeometry.Chart.Graph.value
#print axioms MigrationGeometry.Chart.Graph.df
