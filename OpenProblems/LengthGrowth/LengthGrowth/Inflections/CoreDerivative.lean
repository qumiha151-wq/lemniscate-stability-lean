import LengthGrowth.Inflections.SlopeEstimate
import LengthGrowth.Winding.Evolution

/-! # Uniform convergence of the normalized slope on the fixed core -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open Edge Matching Quarter Corrector

variable {a : Profile} {R D η K M N J ρ F T : ℝ} {g : Forcing}
variable (S : ReadFamily a R D η K M N J ρ F T)

theorem cutoff_derivative {s L : ℝ} (h : 400 ≤ L) (i : s ∈ Icc (0:ℝ) 48) :
    deriv (truncated a L) s = a.p s := by
  have v : truncated a L =ᶠ[𝓝 s] a.k := by
    filter_upwards [gt_mem_nhds (show s < L/8 by linarith [i.2])] with y hy
    rw [truncated,core_one (by linarith) (le_of_lt hy)]
    ring
  exact v.deriv_eq.trans (a.dk s).deriv

theorem reference_limit : Tendsto (fun t => lengthAt R a.w t - a.w*t) atTop (𝓝 R) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp [lengthAt, max_eq_left ht]

theorem physical_deriv {t s : ℝ} (h : 400 ≤ actualQuarter a R (S.offset g) t)
    (i : s ∈ Icc (0:ℝ) 48) :
    let l := actualQuarter a R (S.offset g) t
    let L := lengthAt R a.w t
    S.unitJet g t 1 (s/l) / l - a.p s = L/l * S.ux g t (L*(s/l)) := by
  let l := actualQuarter a R (S.offset g) t
  let L := lengthAt R a.w t
  have p : 0 < l := by unfold l; linarith
  change (l^(1:ℕ) * iteratedDeriv 1 (truncated a l) (l*(s/l)) +
    L^(1:ℕ)*S.ux g t (L*(s/l))) / l - a.p s = L/l * S.ux g t (L*(s/l))
  rw [mul_div_cancel₀ _ p.ne',iteratedDeriv_one,cutoff_derivative h i]
  field_simp
  ring

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.cutoff_derivative
#print axioms LengthGrowth.Inflections.physical_deriv
