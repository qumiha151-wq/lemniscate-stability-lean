import SolitonClassification.Mirror.UniformFast

/-! # A single high-stress threshold keeps the sampled ODE in the open domain -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

theorem safe_phase {δ : ℝ} (d : 0<δ) :
    ∃ B, ∀ (p : Profile), B≤p.H → δ≤p.minimumStress → ∀ (g : p.slow.Chart) (t : ℝ)
      (θ : AddCircle cycle), 0<p.slow.w t+p.H⁻¹*fast ((Profile.viewArc g).x t)
        ((Profile.viewArc g).y t) θ := by
  obtain ⟨C,f⟩ := fast_bound δ
  refine ⟨C/δ+1,fun p b v g t θ => ?_⟩
  let q := fast ((Profile.viewArc g).x t) ((Profile.viewArc g).y t)
  have u : |q θ|≤C := (q.norm_coe_le_norm θ).trans (f p d v g t)
  obtain ⟨_,_,_,r⟩ := p.least_stress
  have l : C<p.H*δ := (div_lt_iff₀ d).mp (by linarith)
  change 0<_+p.H⁻¹*q θ
  rw [inv_mul_eq_div,←neg_lt_iff_pos_add,←neg_div,div_lt_iff₀ p.Hp]
  nlinarith [(abs_le.mp u).1,v.trans (r t),p.Hp]

def Admits (p : Profile) (g : p.slow.Chart) (x : ℝ) (M : ℕ) :=
  ∀ s, ((markTime p x M,small M (markTime p x M)),observed g x M s)∈Reflection.region

theorem safe_observed {δ : ℝ} (d : 0<δ) :
    ∃ B, ∀ (p : Profile), B≤p.H → δ≤p.minimumStress → ∀ {x : ℝ}, Origin p x →
      ∀ (g : p.slow.Chart) {M : ℕ}, 0<M → Admits p g x M := by
  obtain ⟨B,f⟩ := safe_phase d
  refine ⟨B,fun p b v x o g M m s => ⟨traceW_pos g x M s,?_⟩⟩
  rintro _ ⟨θ,rfl⟩
  change 0<traceW g x M s+small M (markTime p x M)*
    fast (traceX g x M s) (traceY g x M s) θ
  rw [small_eq o m,traceW,Profile.view_w,div_mul_eq_mul_div,←add_div]
  exact div_pos (f p b v g _ θ) o.live

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.safe_phase
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.safe_observed
