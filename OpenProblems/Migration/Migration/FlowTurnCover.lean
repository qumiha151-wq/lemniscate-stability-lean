import Migration.FlowTurnAngle

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Turn
open Plane.Inverse

def affine (h v x : ℝ) := h + v * Real.arctan x
def mass (h v x : ℝ) := affine h v x ^ 3 * (1+x^2)
def label (h v : ℝ) := int (mass h v)

theorem dlabel (h v x : ℝ) : HasDerivAt (label h v) (mass h v x) x := by
  apply apply_int
  unfold mass affine
  fun_prop

theorem onto {f g : ℝ → ℝ} (inc : StrictMono f) (cf : Continuous f) (cg : Continuous g)
    (i : Function.LeftInverse g f) : Function.Surjective f := by
  have c : IsClosed (range f) := by
    have e : range f = {x | f (g x) = x} := by
      ext x
      constructor
      · rintro ⟨t,rfl⟩
        exact congrArg f (i t)
      · exact fun h => ⟨g x,h⟩
    rw [e]
    exact isClosed_eq (cf.comp cg) continuous_id
  have o : IsOpen (range f) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y,rfl⟩
    have h := Icc_mem_nhds (inc (show y-1 < y by linarith)) (inc (show y < y+1 by linarith))
    apply mem_of_superset h
    intro z hz
    obtain ⟨a,_,e⟩ := intermediate_value_Icc (show y-1 ≤ y+1 by linarith) cf.continuousOn hz
    exact ⟨a,e⟩
  have e := (isClopen_iff.mp (show IsClopen (range f) from ⟨c,o⟩)).resolve_left
    (range_nonempty f).ne_empty
  exact range_eq_univ.mp e

namespace Profile
variable (p : Profile) (a : ℝ)

theorem mass_id :
    mass (p.offset 0) p.v (p.z a) = p.h a * ‖p.W a‖^2 := by
  rw [mass,Turn.affine,← p.affine,p.norm]
  ring

theorem inverse :
    label (p.offset 0) p.v (p.z a) = a + label (p.offset 0) p.v (p.z 0) := by
  have d (x : ℝ) : HasDerivAt (fun z => label (p.offset 0) p.v (p.z z)-z) 0 x := by
    have r : 0 < p.h x := p.up x
    have g := norm_pos_iff.mpr (p.solidW x)
    convert ((dlabel (p.offset 0) p.v _).comp x (p.dz x)).sub (hasDerivAt_id' x) using 1 <;> try rfl
    rw [p.mass_id]
    field_simp
    ring
  have e := Plane.fixed d a
  linarith only [e]

theorem covers : Function.Surjective p.z := by
  have m : Continuous p.z := continuous_iff_continuousAt.mpr fun x => (p.dz x).continuousAt
  have b : Continuous (label (p.offset 0) p.v) :=
    continuous_iff_continuousAt.mpr fun x => (dlabel _ _ x).continuousAt
  apply onto p.increasing m (b.sub (continuous_const (y := label (p.offset 0) p.v (p.z 0))))
  intro x
  exact sub_eq_iff_eq_add.mpr (p.inverse x)

end Profile

end Turn

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Turn.Profile.inverse
#print axioms MigrationGeometry.Chart.Turn.Profile.covers
