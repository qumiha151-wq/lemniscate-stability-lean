import LengthGrowth.Inflections.FixedMoving
import LengthGrowth.ActualFlow.SeedMain

/-! # A closed corrected seed for the specified profile -/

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

theorem correction_at {a : Profile} (ha : Front a) :
    ∃ η K M N ρ D F J : ℝ, 0 < η ∧ η < a.w/256 ∧ η < 1/8 ∧
        0 < K ∧ 0 ≤ M ∧ 0 ≤ N ∧ 0 < ρ ∧ 0 ≤ D ∧ 0 < F ∧ 0 < J ∧
        ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧ Nonempty (FirstCorrection a R η K M N ρ D F J) := by
  have hw : 0 < a.w := by linarith [ha.freq.1]
  obtain ⟨D,hD,ht⟩ := truncation_bound ha
  obtain ⟨η,K,M,N,hp,hω,hη,hK,hM,hN,hj⟩ := moving_at ha (2+D) (by linarith)
  let ρ := waveRadius ((2+D)/2) (amp K (2+D) M N)
  have hρ : 0 < ρ := waveRadius_pos (by linarith) (by unfold amp; positivity)
  obtain ⟨F,hF,hf⟩ := seed_load ha hw
  obtain ⟨J,hJ,hv⟩ := firstLength_bound ha hw
  refine ⟨η,K,M,N,ρ,D,F,J,hp,hω,hη,hK,hM,hN,hρ,hD,hF,hJ,?_⟩
  filter_upwards [hj,base_small ha hρ,seed_small hF hρ,seed_position ha,seed_length_small hJ,
    eventually_ge_atTop (2:ℝ)] with R h hb hs hq hl hr
  obtain ⟨hR,w,v,m,H⟩ := h
  have hi := (truncated_cont a R).intervalIntegrable 0 R (μ := volume)
  have hd : InDisk R (2+D) (truncated a R) := chord_disk hR hi hD (ht R hR)
  obtain ⟨C,hc⟩ := chord_sensor hR hi (truncated_flat a hR) (hd.sensor (by linarith))
  have hc' := disk_exact hR hK hM hN (by linarith) hd m hi hc (H _ _ hc)
  have he := hb.trans (div_le_div_of_nonneg_right
    (show ρ ≤ R * ρ by simpa using mul_le_mul_of_nonneg_right hR hρ.le)
    (show 0 ≤ 2*R by linarith))
  obtain ⟨P⟩ := hc'.response hR hK he
  have hC := center_bound hR hc.size hc.circle
  obtain ⟨g,hg,hg'⟩ := hf R hR η hω.le
  have had : smallForce R (R*ρ) g := (uniform_force hR ρ g).mpr
    ((hs g hg).trans (div_le_div_of_nonneg_left hρ.le (by norm_num) (by linarith)))
  obtain ⟨hu',hloop⟩ := P.realize hR hi g had
  exact ⟨hr,⟨⟨w,v,C,m,by linarith,P,g,hg',hg,hs g hg,had,hu',(P.closes g had).2.2,hloop,
    P.seed_bound hR hK hF had hg hq,firstLength_zero a R,firstLength_deriv hw hR,
    hv R hR,hl⟩⟩⟩

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.correction_at
