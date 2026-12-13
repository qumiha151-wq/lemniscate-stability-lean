import Migration.FluxRow
import Migration.FluxMass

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


namespace AngularPiece

open Laurent
variable (p : AngularPiece)

open Twin

variable {p} {b : Account} {i : ℕ}

theorem Inputs.source (u : p.Inputs b) (f : Fits b p.S i)
    (cap : ∀ s ∈ Icc 0 p.S, ‖centreDir p.f s‖ ≤ b.G) : p.Source i := by
  have ca : Continuous (fun s => (1+b.G) * (period * (p.defectSize s + b.correction)^2)) :=
    continuous_const.mul (continuous_const.mul ((p.size_cont.add continuous_const).pow 2))
  have k := intervalIntegral.integral_mono_on (μ:=volume) p.size.le
    (p.mass_continuous.intervalIntegrable_of_Icc p.size.le) (ca.intervalIntegrable 0 p.S)
    (fun s hs => p.mass_slice s f.small (cap s hs) (u.v s hs) (u.w s hs) (u.j s hs))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at k
  have j := (rms_shift p.size_cont p.size f.pos (u.correction_nonneg f) u.rms).2
  have r : 0 ≤ (row i).E.cap := by unfold Cubic.cap; positivity
  have g := f.ng
  have per := period_pos
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k (pow_nonneg r 3)) p.size.le).trans
  calc
    _ = period * ((row i).E.cap^3 * (1+b.G)) *
        (p.S * ∫ s in (0:ℝ)..p.S, (p.defectSize s + b.correction)^2) := by ring
    _ ≤ period * ((row i).E.cap^3 * (1+b.G)) *
        (b.A+p.S*b.correction)^2 := mul_le_mul_of_nonneg_left j (by positivity)
    _ = period * ((row i).E.cap^3 * (1+b.G) * (b.A+p.S*b.correction)^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left f.fee per.le).trans_eq (by ring)

variable {F : ℕ → AngularPiece} {B : ℕ → Account}

/-- March in physical order.  Only the scaled mean is carried across a seam. -/
theorem Linked.means (link : Linked B) (h : AllPass F)
    (seam : ∀ j < 453, (F j).f (F j).S = (F (j+1)).f 0)
    (start : ‖centreDir (F 453).f (F 453).S‖ ≤ 31/10^34)
    (tests : ∀ j ≤ 453, (F j).Inputs (B j) ∧ Fits (B j) (F j).S j) :
    ∀ j ≤ 453, ‖(F j).weightedMean (right F 453 j) (F j).S‖ ≤ (B j).incoming := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [weightedMean,show (F 453).radius (right F 453 453) (F 453).S = 8 from scale F 453,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<8)]
    refine le_trans ?_ link.start
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left start (by norm_num)
  | of_succ j hj ih =>
    have t := tests (j+1) hj
    have v := t.1.transfer t.2 (right F 453 (j+1)) ih
      (fun _ hu => h.upper hj hu) (fun _ hu => h.localLower hj hu) 0 ⟨le_rfl,(F _).size.le⟩
    have e : centreDir (F j).f (F j).S = centreDir (F (j+1)).f 0 := by
      simp only [centreDir,seam j hj]
    rw [weightedMean,e,radius_end,right_step F 453 hj]
    exact v.1.trans (link.step j hj)

theorem Linked.sources (link : Linked B) (h : AllPass F)
    (seam : ∀ j < 453, (F j).f (F j).S = (F (j+1)).f 0)
    (start : ‖centreDir (F 453).f (F 453).S‖ ≤ 31/10^34)
    (tests : ∀ j ≤ 453, (F j).Inputs (B j) ∧ Fits (B j) (F j).S j) :
    ∀ j ≤ 453, (F j).Source j := by
  intro j hj
  have t := tests j hj
  refine t.1.source t.2 fun s hs => ?_
  exact (t.1.transfer t.2 _ (link.means h seam start tests j hj)
    (fun _ hu => h.upper hj hu) (fun _ hu => h.localLower hj hu) s hs).2

end AngularPiece


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Inputs.source
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Linked.means
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Linked.sources
