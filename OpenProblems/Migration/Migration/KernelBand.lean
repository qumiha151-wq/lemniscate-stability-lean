import Migration.ClockworkFinal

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

variable (α β : ℝ)

def deviation (j i : ℕ) (z : ℝ × ℝ) (θ x : ℝ) : ℝ :=
  let T := (P i).t z.2
  let Y := (P j).orbit z.1 (max ((P j).t z.1 - T) 0)
  let σ := (P j).measureAt z.1 T / (period * k i)
  max (α * |σ * curvature Y x - u i z.2 (x + θ)|)
    (|σ^3 * curvatureSecond Y x| / β)

def Band (R : ℝ → ℝ → Prop) : Test := fun j i => Align (deviation P k u α β j i) R

variable {P k u α β} {i j : ℕ}

theorem deviation_cont (P : ℕ → Panel) (k : ℕ → ℝ) (α β : ℝ)
    (joint : Continuous (Function.uncurry (u i))) (j : ℕ) :
    Continuous (fun v : ((ℝ × ℝ) × ℝ) × ℝ => deviation P k u α β j i v.1.1 v.1.2 v.2) := by
  let Z := ((ℝ × ℝ) × ℝ) × ℝ
  have ca : Continuous (fun v : Z => v.1.1.1) := continuous_fst.fst.fst
  have cs : Continuous (fun v : Z => v.1.1.2) := continuous_fst.fst.snd
  have ct := (P i).st.continuous.comp cs
  have cy := (ca.prodMk (((P j).st.continuous.comp ca).sub ct)).prodMk continuous_snd
  have cv := (P j).orbit_curvature_cont.comp cy
  have cj := (P j).orbit_second_cont.comp cy
  have cu := joint.comp (cs.prodMk (continuous_snd.add continuous_fst.snd))
  have cr := ((P j).measureAt_cont.comp (ca.prodMk ct)).div_const (period * k i)
  exact (continuous_const.mul ((cr.mul cv).sub cu).abs).max (((cr.pow 3).mul cj).abs.div_const β)

theorem band_relax (z : ℝ × ℝ) (h : Band P k u α β (· < ·) j i z) :
    Band P k u α β (· ≤ ·) j i z := by
  obtain ⟨θ,ht,f⟩ := h
  exact ⟨θ,ht,fun x hx => (f x hx).le⟩

theorem band_seam {s : ℝ} (join : (P j).Joins (P (j+1)))
    (h : Band P k u α β (· < ·) j i ((P j).S,s)) :
    Band P k u α β (· < ·) (j+1) i (0,s) := by
  obtain ⟨θ,ht,f⟩ := h
  refine ⟨θ,ht,?_⟩
  intro x hx
  have e := f x hx
  simp only [deviation,join.measure_eq,join.time,join.orbit_eq _ (le_max_right _ _)] at e
  exact e


end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.deviation_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.band_relax
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.band_seam
