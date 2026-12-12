import LengthGrowth.ActualFlow.ChordExact
import LengthGrowth.ActualFlow.ChordDisk

/-! Simultaneous exact initial turning and position increments. The
length-independent range is valid for all long arcs with a circular end and a
bounded displacement from their starting point. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Matching Quarter Corrector

theorem disk_initial :
    ∃ a : Profile, Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 ∧
      B a.k = 0 ∧ a.k 0 = 0 ∧ deriv (deriv a.k) 0 = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧
        ∀ D : ℝ, 2 ≤ D → ∃ R₀ K M N ρ : ℝ, 1 ≤ R₀ ∧ 0 < K ∧ 0 ≤ M ∧ 0 ≤ N ∧ 0 < ρ ∧
          ∀ R : ℝ, R₀ ≤ R → ∃ w v : ℝ → ℝ, Modes R M N a.w η w v ∧
            ∀ k : ℝ → ℝ, IntervalIntegrable k volume 0 R → (∀ x ∈ Icc (R/2) R, k x = 1) →
              InDisk R D k →
              ∃ C : ℝ, Sensor R D C (weight R k) ∧ ExactData a η R C K (R*ρ) k w v := by
  obtain ⟨a,ha,hω,hw,he,h₀,h₂,hi⟩ := joint_moving_inverse
  refine ⟨a,ha,hω,hw,he,h₀,h₂,fun ε hε => ?_⟩
  obtain ⟨η,hp,hu,hη,hs⟩ := hi ε hε
  refine ⟨η,hp,hu,hη,fun D hD => ?_⟩
  have hd : 0 ≤ D := by linarith
  obtain ⟨r,K,M,N,hr,hK,hM,hN,hj⟩ := hs D hd
  have hA : 0 < amp K D M N := by unfold amp; positivity
  refine ⟨r,K,M,N,waveRadius (D/2) (amp K D M N),hr,hK,hM,hN,
    waveRadius_pos (by linarith) hA,fun R hR => ?_⟩
  obtain ⟨w,v,m,hv⟩ := hj R hR
  refine ⟨w,v,m,fun k hk hflat hb => ?_⟩
  obtain ⟨C,hc⟩ := chord_sensor (hr.trans hR) hk hflat (hb.sensor hd)
  exact ⟨C,hc,disk_exact (hr.trans hR) hK hM hN hD hb m hk hc (hv _ _ hc)⟩

theorem disk_closed_initial :
    ∃ a : Profile, Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 ∧
      B a.k = 0 ∧ a.k 0 = 0 ∧ deriv (deriv a.k) 0 = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ η K M N ρ D : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧
        0 < K ∧ 0 ≤ M ∧ 0 ≤ N ∧ 0 < ρ ∧ 0 ≤ D ∧
        ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ |position R (truncated a R)| ≤ ρ / (2 * R) ∧
          ∃ (w v : ℝ → ℝ) (C : ℝ), Modes R M N a.w η w v ∧ |C| ≤ 3+D ∧
            Nonempty (Response a R η C K (R*ρ) (truncated a R) w v) := by
  obtain ⟨a,ha,hω,hw,he,h₀,h₂,hi⟩ := disk_initial
  obtain ⟨D,hD,ht⟩ := truncation_bound ha
  refine ⟨a,ha,hω,hw,he,h₀,h₂,fun ε hε => ?_⟩
  obtain ⟨η,hp,hu,hη,hs⟩ := hi ε hε
  obtain ⟨r,K,M,N,ρ,hr,hK,hM,hN,hρ,hj⟩ := hs (2+D) (by linarith)
  refine ⟨η,K,M,N,ρ,D,hp,hu,hη,hK,hM,hN,hρ,hD,?_⟩
  filter_upwards [eventually_ge_atTop r,base_small ha hρ] with R hR hb
  have h₁ := hr.trans hR
  obtain ⟨w,v,m,hv⟩ := hj R hR
  have hi := (truncated_cont a R).intervalIntegrable 0 R (μ := volume)
  have hs' : InDisk R (2+D) (truncated a R) := chord_disk h₁ hi hD (ht R h₁)
  obtain ⟨C,hc₀,hc⟩ := hv _ hi (truncated_flat a h₁) hs'
  have hC := center_bound h₁ hc₀.size hc₀.circle
  have hp' : 0 < R := by linarith
  have hq := hb.trans (div_le_div_of_nonneg_right
    (show ρ ≤ R * ρ by simpa using mul_le_mul_of_nonneg_right h₁ hρ.le)
    (show 0 ≤ 2*R by positivity))
  exact ⟨h₁,hb,w,v,C,m,by linarith,hc.response h₁ hK hq⟩


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.disk_closed_initial
#print axioms LengthGrowth.RotatingFront.Rows.Join.disk_initial
