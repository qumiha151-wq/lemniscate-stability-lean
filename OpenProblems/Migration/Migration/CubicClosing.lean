import Migration.CubicIncoming

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric AngularPiece LocalRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Archive
open Twin

theorem size_join (a : Archive) {i : ℕ} (hi : i < 453) :
    a.chordSize i (LabelRate.h (453-i)) = a.chordSize (i+1) 0 := by
  have p := LabelRate.h_pos (453-i) (by omega)
  have v : a.p i (LabelRate.h (453-i)) = a.p (i+1) 0 := by
    rw [Archive.p,Archive.p,path_end p,path_zero]
  have c : centreDir (a.p i) (LabelRate.h (453-i)) = centreDir (a.p (i+1)) 0 := by
    simp only [centreDir,v]
  rw [chordSize,chordSize,c,logFit,logFit,div_self p.ne',sub_self,zero_div,sub_zero,
    Cubic.eval_zero,Cubic.eval_one,(Twin.valid hi.le).2.1]

theorem size_initial (a : Archive) :
    a.chordSize 453 (LabelRate.h (453-453)) ≤ 1/10000 := by
  have p := LabelRate.h_pos (453-453) (by omega)
  have h : a.p 453 (LabelRate.h (453-453)) = rawInitial := by
    rw [Archive.p,path_end p]
    exact scalar_initial
  rw [chordSize,logFit,div_self p.ne',sub_self,Cubic.eval_zero,Twin.initial.1,
    Int.cast_zero,zero_div,Real.exp_zero,one_mul,centreDir_initial h,norm_neg]
  exact discarded_le_1296e36.trans (by norm_num)

variable {a : Archive}

/-- March from the prescribed initial angle. This establishes the
regularity needed to construct the pieces without a distance archive. -/
theorem Evidence.small (e : a.Evidence) : a.Small := by
  have endpoint (j : ℕ) (hj : j ≤ 453) :
      a.chordSize j (LabelRate.h (453-j)) ≤ (454-(j:ℝ))/10000 := by
    induction hj using Nat.decreasingInduction with
    | self => simpa using (a.size_initial.trans
        (by norm_num : (1:ℝ)/10000 ≤ (454-((453:ℕ):ℝ))/10000))
    | of_succ j hj ih =>
      rw [a.size_join hj]
      have b := e.single hj (ih.trans (by have := Nat.cast_nonneg (α:=ℝ) (j+1); linarith))
        (left_mem_Icc.mpr (LabelRate.h_pos _ (by omega)).le)
      apply b.trans
      apply (add_le_add ih (le_refl (1/10000:ℝ))).trans
      push_cast
      exact le_of_eq (by ring)
  intro j hj s hs
  have y := (endpoint j hj).trans (by
    have := Nat.cast_nonneg (α:=ℝ) j
    linarith : (454-(j:ℝ))/10000 ≤ 1/10)
  linarith only [a.chord_lower hj hs,e.single hj y hs,y]

end Archive

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.size_join
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.size_initial
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Evidence.small
