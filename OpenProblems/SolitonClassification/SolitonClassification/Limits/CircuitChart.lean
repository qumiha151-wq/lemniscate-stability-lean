import SolitonClassification.Limits.CircuitAdvance

/-! # A high-stress phase chart using only a stress floor and support periodicity -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

open Radius
namespace Circuit
variable (p : Circuit)

def minimumStress := sInf (range p.slow.w)

theorem least_stress :
    ∃ t∈Ico 0 p.length, p.slow.w t=p.minimumStress ∧ ∀ x, p.minimumStress≤p.slow.w x := by
  have k := p.w_period p.lap
  obtain ⟨s,v⟩ := Pitch.peak p.slow.w_c.neg (fun x => congrArg Neg.neg (k x)) p.length_pos
  have e : IsLeast (range p.slow.w) (p.slow.w s) := by
    refine ⟨mem_range_self _,?_⟩
    rintro _ ⟨t,rfl⟩
    exact neg_le_neg_iff.mp (v t)
  obtain ⟨t,i,j⟩ := k.exists_mem_Ico p.length_pos s 0
  rw [zero_add] at i
  rw [minimumStress,e.csInf_eq]
  exact ⟨t,i,j.symm,fun x => e.2 (mem_range_self x)⟩

theorem speed_bound {δ : ℝ} (d : 0<δ) (h : δ≤p.minimumStress) (x : ℝ) :
    |p.slow.speed x-√(p.slow.w x)|≤ universal/(2*δ)/p.slow.rate := by
  obtain ⟨_,_,_,k⟩ := p.least_stress
  have i := h.trans (k x)
  have j := p.slow.rate_pos
  apply (p.slow.speed_error (d.trans_le i)).trans
  have c := p.force_bound x
  have b := (abs_nonneg _).trans c
  gcongr



theorem phase_floor {δ : ℝ} (d : 0<δ) :
    ∃ R, ∀ p : Circuit, R≤p.H → δ≤p.minimumStress → ∀ t, √δ/2≤p.slow.speed t := by
  have c := Real.sqrt_pos.mpr d
  refine ⟨Circuit.universal/(2*δ)/(√δ/2)*√2,fun p k h t => ?_⟩
  obtain ⟨_,_,_,g⟩ := p.least_stress
  have j : Circuit.universal/(2*δ)/p.slow.rate≤√δ/2 := by
    rw [div_le_iff₀ p.slow.rate_pos,mul_comm _ p.slow.rate,←div_le_iff₀ (by positivity : 0<√δ/2),
      p.rate_eq,le_div_iff₀ (by positivity)]
    exact k
  linarith [(abs_le.mp ((p.speed_bound d h t).trans j)).1,Real.sqrt_le_sqrt (h.trans (g t))]

theorem high_chart {δ : ℝ} (d : 0<δ) :
    ∃ R, ∀ p : Circuit, R≤p.H → δ≤p.minimumStress → Nonempty p.slow.Chart := by
  obtain ⟨R,r⟩ := phase_floor d
  refine ⟨R,fun p k h => ?_⟩
  obtain ⟨_,_,_,g⟩ := p.least_stress
  exact p.slow.chart_exists (fun t => d.trans_le (h.trans (g t)))
    (by positivity : 0<√δ/2) (r _ k h)

end Circuit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Circuit.least_stress
#print axioms ClosedSimilarity.Limits.Exponential.Circuit.high_chart
