import SolitonClassification.Limits.MovingCycle

/-! # Choose the amplitude from the stress at the positive crest -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

def relativeScale {p : Profile} (g : p.slow.Chart) := √(p.slow.w (g.time 0))
def parameter {p : Profile} (g : p.slow.Chart) := (p.slow.rate*(relativeScale g)^2)⁻¹

theorem rel_pos {p : Profile} (g : p.slow.Chart) : 0<relativeScale g :=
  Real.sqrt_pos.mpr (g.live _)

theorem par_pos {p : Profile} (g : p.slow.Chart) : 0<parameter g :=
  inv_pos.mpr (mul_pos p.slow.rate_pos (sq_pos_of_pos (rel_pos g)))

theorem at_parameter {p : Profile} (g : p.slow.Chart) {y : ℝ} {z : Box}
    (i : Regular (parameter g) y z) :
    Scaled p.slow.rate (relativeScale g) (parameter g) y z := by
  have k := p.slow.rate_pos
  have l := rel_pos g
  refine ⟨i,k,l,?_⟩
  rw [parameter,mul_assoc,inv_mul_cancel₀ (by positivity)]

theorem parameter_limits {p : ℕ → Profile} {q : ℝ} (g : ∀ n, (p n).slow.Chart)
    (h : Tendsto (fun n => (p n).slow.rate) atTop atTop)
    (m : Near (fun n => state (p n)) (circle q)) :
    Tendsto (fun n => relativeScale (g n)) atTop (𝓝 1) ∧
    Tendsto (fun n => parameter (g n)) atTop (𝓝 0) := by
  have i := m.sample tendsto_id (fun n => (g n).time 0)
  have a : Tendsto (fun n => relativeScale (g n)) atTop (𝓝 (√1)) :=
    i.snd_nhds.snd_nhds.fst_nhds.sqrt
  rw [Real.sqrt_one] at a
  exact ⟨a,(h.atTop_mul_pos (by norm_num) (a.pow 2)).inv_tendsto_atTop⟩

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.parameter_limits
