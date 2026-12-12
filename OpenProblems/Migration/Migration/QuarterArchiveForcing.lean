import Migration.QuarterArchiveRate
import Migration.QuarterModalDefect
import Migration.RestartDuhamelFromPDE

/-! For the actual first archive, project the time derivative plus the
fourth spatial derivative to the forced modes used in the error estimate. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MigrationGeometry.RestartDuhamel.PhysicalModes.SmoothSlab
open Quarter
variable {h : ℝ}
set_option maxHeartbeats 800000

def source (c : SmoothSlab h) (hh : 0<h) (D : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  D t x + iteratedDeriv 4 (c.extend hh t) x

def forcing (c : SmoothSlab h) (hh : 0<h) (D : ℝ → ℝ → ℂ) (n : ℤ) (t : ℝ) : ℂ :=
  coeff (c.source hh D t) n

theorem source_joint (c : SmoothSlab h) (hh : 0<h) (D : ℝ → ℝ → ℂ)
    (cd : Continuous (fun z : ℝ×ℝ => D z.1 z.2)) :
    Continuous (fun z : ℝ×ℝ => c.source hh D z.1 z.2) := by
  have cm : Continuous (fun z:ℝ×ℝ => (projIcc 0 h hh.le z.1,z.2)) :=
    (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  have cp := c.continuousFourth.comp cm
  exact continuous_add.comp (cd.prodMk cp)

theorem forcing_cont (c : SmoothSlab h) (hh : 0<h) (D : ℝ → ℝ → ℂ)
    (cd : Continuous (fun z : ℝ×ℝ => D z.1 z.2)) (n : ℤ) :
    Continuous (c.forcing hh D n) := by
  unfold forcing
  simp only [coeff_integral]
  have ci := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun t s => character n s*c.source hh D t s)
    (((character_cont n).comp continuous_snd).mul (c.source_joint hh D cd)) 0 period
  exact ci.const_smul (1/period:ℝ)

theorem forced_spectrum (c : SmoothSlab h) (hh : 0<h) (D : ℝ → ℝ → ℂ)
    (cd : Continuous (fun z : ℝ×ℝ => D z.1 z.2))
    (der : ∀ t∈Ioo 0 h, ∀ x, HasDerivAt (fun r => c.extend hh r x) (D t x) t) :
    forcedModes hh c.spectrum (c.forcing hh D) := by
  intro n t ht
  have cm : Continuous (fun z:ℝ×ℝ => (projIcc 0 h hh.le z.1,z.2)) :=
    (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  have cn := c.source_joint hh D cd
  have ode (r : ℝ) (hr : r∈Ioo 0 h) (x : ℝ) (_ : x∈Icc 0 period) :
      HasDerivAt (fun y => c.extend hh y x)
        (c.source hh D r x - iteratedDeriv 4 (c.extend hh r) x) r := by
    rw [source, add_sub_cancel_right]
    exact der r hr x
  exact project_pde (F:=c.extend hh) (N:=c.source hh D) isOpen_Ioo
    (c.continuous.comp cm).continuousOn cn.continuousOn (c.continuousFourth.comp cm).continuousOn
    (fun _ _ => c.periodic _) (fun _ _ => c.smooth _)
    (fun _ _ => cn.comp (continuous_const.prodMk continuous_id)) ode n ht

end MigrationGeometry.RestartDuhamel.PhysicalModes.SmoothSlab

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel PhysicalModes Quarter

def windowRate (i : ℕ) (t x : ℝ) := archiveRate ((i:ℝ)*duration+t) x

theorem windowRate_cont (i : ℕ) : Continuous (fun z : ℝ×ℝ => windowRate i z.1 z.2) :=
  archiveRate_cont.comp (show Continuous (fun z : ℝ×ℝ => ((i:ℝ)*duration+z.1,z.2)) from
    (continuous_const.add continuous_fst).prodMk continuous_snd)

theorem archive_forced (i : ℕ) (hi : i<4) :
    forcedModes duration_pos (archivePath i)
      ((archiveSlab i).forcing duration_pos (windowRate i)) := by
  apply SmoothSlab.forced_spectrum _ _ _ (windowRate_cont i)
  intro t ht x
  apply (archiveRate_deriv i hi x ht).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  change archive (i*duration + (projIcc 0 duration duration_pos.le r).val) x = _
  rw [projIcc_of_mem duration_pos.le (Ioo_subset_Icc_self hr)]

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.archive_forced
