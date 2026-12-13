import Migration.ScalarBox
import Migration.ScalarTransfer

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



namespace Harmonic

def difference (u v : Harmonic) : Harmonic :=
  ⟨u.dc-v.dc,fun k => u.c k - v.c k⟩

theorem render_cont (a : Harmonic) (S : Finset ℤ) : Continuous (a.render S) :=
  continuous_const.add (continuous_const.mul
    (Complex.continuous_re.comp (factor_cont S a.c)))

variable {n : ℕ} (a b : Harmonic) (t : Fin n → Harmonic)

theorem difference_blend (h s : ℝ) (q : Harmonic) (k : ℤ) :
    (a.blend b t h s).c k - q.c k =
    ((a.difference q).blend (b.difference q) t h s).c k := by
  simp only [blend,collect,times,plus,difference,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem close (S : Finset ℤ) (q : Harmonic) (pos : ∀ k ∈ S, 0 < k)
    (dist : ∑ k ∈ S, (majorant (a.difference q) (b.difference q) t k)^2 ≤ 9/50)
    (small : ‖meanX (fun x => direction (q.render S x))‖ ≤ 1/15)
    {h s : ℝ} (hh : 0 < h) (hs : s ∈ Icc 0 h) :
    ‖meanX (fun x => direction ((a.blend b t h s).render S x))‖ ≤ 2/3 := by
  let u := a.blend b t h s
  apply transfer_coeff S (fun k => u.c k - q.c k) (u.dc-q.dc) _ pos
    (u.render_cont S) (q.render_cont S) _ small
  · intro x
    simp only [render,factor,sub_mul,Finset.sum_sub_distrib,Complex.sub_re]
    ring
  · refine le_trans (Finset.sum_le_sum ?_) dist
    intro k _
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold u
    rw [difference_blend]
    exact blend_norm _ _ _ hh hs _

theorem energy (S : Finset ℤ) (pos : ∀ k ∈ S, 0 < k)
    (bound : ∑ k ∈ S, ((k:ℝ)*a.majorant b t k)^2 ≤ 1606)
    {h s : ℝ} (hh : 0 < h) (hs : s ∈ Icc 0 h) :
    jetEn 1 ((a.blend b t h s).render S) ≤ 42000 := by
  let u := a.blend b t h s
  rw [spectral_energy_exact (q:=(a.blend b t h s).render S) S u.c u.dc (fun _ => rfl) pos]
  apply le_trans (mul_le_mul_of_nonneg_left ((a.blend_sq b t S hh hs).trans bound)
    (mul_nonneg (by norm_num) period_pos.le))
  unfold period
  linarith only [Real.pi_lt_d4]

end Harmonic


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Harmonic.render_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Harmonic.difference_blend
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Harmonic.close
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Harmonic.energy
