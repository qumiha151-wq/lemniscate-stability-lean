import LengthGrowth.Inflections.FixedSeed
import LengthGrowth.ActualFlow.BellOutcome

/-! # Closing the nonlinear problem with a prescribed stationary profile -/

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

theorem solved_at {a : Profile} (ha : Front a) :
    ∃ D η K M N J ρ F T : ℝ, 0 < η ∧ η < a.w/256 ∧
      ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧ ∃ (S : ReadFamily a R D η K M N J ρ F T)
        (g : Forcing), S.solves (1/R) g := by
  have hw : 0 < a.w := by linarith [ha.freq.1]
  obtain ⟨D,hD,hd⟩ := end_ready ha hw
  obtain ⟨η,K,M,N,ρ,J,F,T,hp,hω,hη,hK,hM,hN,hρ,hJ,hF,hT,ht⟩ := correction_at ha
  have hr := readRadius_pos hD hw hp hK hM hN hρ J
  refine ⟨D,η,K,M,N,J,ρ,F,T,hp,hω,?_⟩
  obtain ⟨G,hG,hb⟩ := ReadFamily.rest_uniform ha hw hD hp hω.le K M N J ρ F T
  filter_upwards [hd,ht,seed_small hF hr,base_small ha hr,hb,
    ReadFamily.weak_outcome ha hw hD hp K M N J ρ F T hG] with R H hx hg hv h hq
  obtain ⟨hR,⟨s⟩⟩ := hx
  have hu : readRadius D a.w η K M N J ρ / (2*R) ≤ readRadius D a.w η K M N J ρ / 2 :=
    div_le_div_of_nonneg_left hr.le (by norm_num) (by linarith)
  let S : ReadFamily a R D η K M N J ρ F T :=
    ⟨s,⟨H,hp,hη.le,hK,hM,hN,hρ,hv.trans hu⟩,(hg _ s.size).trans hu⟩
  obtain ⟨g,r,_⟩ := hq S (h S)
  exact ⟨hR,S,g,r.1⟩

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.solved_at
