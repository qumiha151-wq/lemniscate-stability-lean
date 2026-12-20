import SolitonClassification.Cycles.RepeatChain

/-! # Fix a zero phase within one fast period of the maximum-stress origin -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

variable {p : Profile} (g : p.slow.Chart)

def Near (s : ℝ) := p.SectionAt s ∧ s∈Ico (g.time.symm 0) (g.time.symm 0+p.slow.step)

theorem near_exists : ∃ s, Near g s := by
  obtain ⟨k,i,_⟩ := existsUnique_add_zsmul_mem_Ico p.slow.step_pos 0 (g.time.symm 0)
  rw [zero_add,zsmul_eq_mul] at i
  refine ⟨k*p.slow.step,?_,i⟩
  intro f s
  rw [mul_add,mul_left_comm p.slow.rate,Motion.step,mul_div_cancel₀ _ p.slow.rate_pos.ne',
    (at_p f).int_mul k]

theorem near_bound {s c : ℝ} (a : Near g s) (i : 0<c) (h : ∀ t, c≤p.slow.speed t) :
    0≤g.time s ∧ g.time s≤p.slow.step/c := by
  have w : 0≤g.time s := by simpa only [g.time.apply_symm_apply] using g.time.monotone a.2.1
  have k := mul_sub_le_image_sub_of_le_deriv
    (show Differentiable ℝ g.time.symm from fun x => (g.derivative x).differentiableAt)
    (fun x => (h x).trans_eq (g.derivative x).deriv.symm) w
  rw [sub_zero,g.time.symm_apply_apply] at k
  exact ⟨w,(le_div_iff₀ i).mpr (by linarith [a.2.2])⟩

theorem near_limit {p : ℕ → Profile} (g : ∀ n, (p n).slow.Chart)
    {r : ℕ → ℝ} (u : ∀ n, Near (g n) (r n)) {δ : ℝ} (d : 0<δ)
    (b : ∀ n, δ≤(p n).minimumStress) (w : Tendsto (fun n => (p n).H) atTop atTop) :
    Tendsto (fun n => (g n).time (r n)) atTop (𝓝 0) := by
  obtain ⟨R,k⟩ := phase_floor d
  have h : Tendsto (fun n => (p n).slow.rate) atTop atTop := by
    simp_rw [Profile.rate_eq]
    exact w.atTop_div_const (by positivity)
  have s : Tendsto (fun n => (p n).slow.step) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h
  have t := s.div_const (√δ/2)
  rw [zero_div] at t
  have q := (w.eventually (eventually_ge_atTop R)).mono fun n a =>
    near_bound _ (u n) (by positivity : 0<√δ/2) (k _ a (b n))
  exact squeeze_zero' (q.mono fun _ h => h.1) (q.mono fun _ h => h.2) t

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.near_exists
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.near_limit
