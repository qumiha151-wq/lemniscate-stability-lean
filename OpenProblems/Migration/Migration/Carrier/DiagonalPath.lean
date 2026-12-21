import Migration.Carrier.TrackDefect
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Differentiate on the physical diagonal by translating both phases from a free base point -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : CellPoint → F} {J : Set ℝ} {δ e : ℝ}

def along (p : CellPoint) (s : ℝ) : CellPoint :=
  (p.1,p.2.1+s,p.2.2.1,p.2.2.2+p.1*s)

def localPath (f : CellPoint → F) (p : CellPoint) (s : ℝ) := f (along p s)

theorem along_zero (p : CellPoint) : along p 0 = p := by
  simp [along]

theorem along_smooth : ContDiff ℝ ∞ (Function.uncurry along) :=
  contDiff_fst.fst.prodMk ((contDiff_fst.snd.fst.add contDiff_snd).prodMk
    (contDiff_fst.snd.snd.fst.prodMk (contDiff_fst.snd.snd.snd.add
      (contDiff_fst.fst.mul contDiff_snd))))

theorem path_smooth {p : CellPoint} (d : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (Function.uncurry (localPath f)) (p,0) := by
  have v : ContDiffAt ℝ ∞ f (Function.uncurry along (p,0)) := by
    simpa only [Function.uncurry,along_zero] using d
  exact v.comp (p,0) along_smooth.contDiffAt

omit [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem path_repeat (r : Repeats (fun q => f (e,q))) :
    Repeats (fun q => localPath f (e,q)) := by
  constructor
  · intro t a x
    funext s
    simp only [localPath,along,add_right_comm x (2*π) s]
    exact r.fast _ _ _
  · intro x t a
    funext s
    simp only [localPath,along,add_right_comm a (2*π) (e*s)]
    exact r.slow _ _ _

theorem path_shift (f : CellPoint → F) (e t x s : ℝ) :
    localPath f (e,x,t,e*x) s = f (e,x+s,t,e*(x+s)) := by
  simp only [localPath,along,mul_add]

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.along_smooth
#print axioms MigrationGeometry.Carrier.Modulation.path_smooth
#print axioms MigrationGeometry.Carrier.Modulation.path_repeat
#print axioms MigrationGeometry.Carrier.Modulation.path_shift
