import Migration.Carrier.WidthDerivative

/-! # The actual periodic normal graph and its velocity in the stationary frame -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {s t r : ℝ}

def graph (t s : ℝ) : ℂ := wave s + ((t * V.v s : ℝ) : ℂ) * N s
def along (t s : ℝ) := 1 - t * (k s * V.v s)
def across (t s : ℝ) := t * V.u s
def velocity (t s : ℝ) := (V.along t s : ℂ)*T s + (V.across t s : ℂ)*N s
def speed (t s : ℝ) := √(V.along t s ^2 + V.across t s ^2)
def angle (t s : ℝ) := heading s + arctan (V.across t s / V.along t s)

@[simp] theorem graph_zero : V.graph 0 = wave := by funext s; simp [graph]
@[simp] theorem along_zero (s : ℝ) : V.along 0 s = 1 := by simp [along]
@[simp] theorem across_zero (s : ℝ) : V.across 0 s = 0 := zero_mul _
@[simp] theorem speed_zero (s : ℝ) : V.speed 0 s = 1 := by simp [speed]
@[simp] theorem angle_zero : V.angle 0 = heading := by funext s; simp [angle]

theorem graph_d (t s : ℝ) : HasDerivAt (V.graph t) (V.velocity t s) s := by
  apply ((wave_d s).add (((V.dv s).const_mul t).ofReal_comp.mul (N_d s))).congr_deriv
  unfold velocity along across
  push_cast
  ring

theorem graph_shift (h : Function.Periodic V.v (2*π)) (t s : ℝ) :
    V.graph t (s+2*π) = V.graph t s + step := by
  rw [graph,graph,wave_advance,h s,N,N,T_period s]
  ring

theorem angle_period (h : Function.Periodic V.v (2*π)) (t : ℝ) :
    Function.Periodic (V.angle t) (2*π) := by
  intro s
  simp only [angle,along,across,heading_period s,k_period s,h s,periodic_d V.dv h s]

theorem along_cont : Continuous (Function.uncurry V.along) :=
  continuous_const.sub (continuous_fst.mul
    ((k_cont.comp continuous_snd).mul (V.cv.comp continuous_snd)))

theorem regular_near (h : Function.Periodic V.v (2*π)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ s, 0 < V.along t s := by
  have d : ∀ᶠ t in 𝓝 (0:ℝ), ∀ s ∈ cell, 0 < V.along t s := by
    apply slice cell_compact
    intro s _
    exact V.along_cont.continuousAt.eventually
      (lt_mem_nhds (show 0 < Function.uncurry V.along (0,s) by simp [Function.uncurry]))
  filter_upwards [d] with t b s
  have q : Function.Periodic (V.along t) (2*π) := fun s => by
    simp only [along,k_period s,h s]
  obtain ⟨x,y,m⟩ := q.exists_mem_Ico period_pos s 0
  rw [zero_add] at y
  rw [m]; exact b x (Ico_subset_Icc_self y)

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.graph_d
#print axioms MigrationGeometry.Carrier.Jet.graph_shift
#print axioms MigrationGeometry.Carrier.Jet.regular_near
