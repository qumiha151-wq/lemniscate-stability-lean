import SolitonClassification.Counting.BandsEverywhere

/-! # One angle bound suffices for all high-stress profiles at fixed turning and stress floor. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

theorem band_threshold {N : ℕ} {δ : ℝ} (i : 0<N) (j : 0<δ) :
    ∃ K, 1<K ∧ ∀ p : Profile, K≤p.H → δ≤p.minimumStress →
      ∀ M : ℕ, Periods N M p → ∀ g : p.slow.Chart,
        ∃ d, Grid g d N M ∧ BandGrid g d N M K := by
  by_contra! bad
  let K (n : ℕ) : ℝ := n+2
  have l₀ : Tendsto K atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ)≤K n from le_add_of_nonneg_right (by norm_num))
      tendsto_natCast_atTop_atTop
  choose p u₀ b M y g w using fun n => bad (K n) (by unfold K; linarith [Nat.cast_nonneg (α:=ℝ) n])
  have h : Tendsto (fun n => (p n).H) atTop atTop := tendsto_atTop_mono u₀ l₀
  obtain ⟨φ,Y,W,L,f,a,l,e,_,m,u,_⟩ :=
    fixed_turn j h (fun n => stress_lower (b n)) N (fun n => (y n).winding)
  obtain ⟨S,o⟩ := high_safe j
  have v := h.comp f.tendsto_atTop
  let s : Series := ⟨p ∘ φ,fun n => g (φ n),v,coefficients a,
    (v.eventually (eventually_ge_atTop S)).mono fun n t => o _ t (b (φ n)) _⟩
  obtain ⟨σ,k⟩ := e.signed
  obtain ⟨α,d,r⟩ := get_launch (s:=s) j (fun n => b (φ n)) a e k
  have t : Turns s σ (ratio Y) N (M ∘ φ) :=
    ⟨i,e.ratio_bounds.1,k.1,all_turns (s:=s) i (fun n => y (φ n)) u.changes,
      fun n => (y (φ n)).prime,fun n => (y (φ n)).toCounted.runs _,
      signed_winding i (fun n => (y (φ n)).winding) a e l m k⟩
  let c : Survey N := ⟨s,σ,ratio Y,-crest,M ∘ φ,α,d,t,r⟩
  obtain ⟨n,C,D⟩ := (c.grid.and (c.bands (l₀.comp f.tendsto_atTop))).exists
  exact w (φ n) _ C D

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.band_threshold
