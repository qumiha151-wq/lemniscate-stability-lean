import LengthGrowth.ActualFlow.WaveBound
import LengthGrowth.ActualFlow.WaveLimit
import LengthGrowth.ActualFlow.ArcConcrete

/-! In the notation of ExactData, the radius parameter is R times
a fixed positive constant. Thus the allowed magnitude, obtained
by dividing this parameter by R, is uniform. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Matching Quarter Corrector

theorem common_turn {R D : ℝ} {k f g : ℝ → ℝ} (hR : 1 ≤ R) (hk : Continuous k)
    (hD : (∫ x in (0:ℝ)..R, |k x-1|) ≤ D)
    (hf : IntervalIntegrable f volume 0 R) (hg : IntervalIntegrable g volume 0 R)
    (ht : (∫ x in (0:ℝ)..R, f x) = ∫ x in (0:ℝ)..R, g x) :
    |remainder R k f - remainder R k g| ≤
      (1+D) * (massNorm R f + massNorm R g) * massNorm R (f-g) := by
  have he : phase R f 0 = phase R g 0 := ht
  rw [wave_integral hR hk hf,wave_integral hR hk hg,he,add_sub_add_left_eq_sub]
  exact wave_term_diff hR hk hD hf hg

theorem uniform_admissible {R : ℝ} (hR : 1 ≤ R) (δ : ℝ) (I : Input) :
    Admissible R (R*δ) I ↔ magnitude R I ≤ δ := by
  rw [Admissible,mul_div_cancel_left₀ _ (show R ≠ 0 by linarith)]

theorem uniform_force {R : ℝ} (hR : 1 ≤ R) (δ : ℝ) (g : Forcing) :
    smallForce R (R*δ) g ↔ Real.sqrt R * ‖g‖ ≤ δ/2 := by
  have hp : 0 < R := by linarith
  rw [smallForce,show R*δ/(2*R) = δ/2 by field_simp]

theorem uniform_exact {a : Profile} {η R C K M N D : ℝ} {k w v : ℝ → ℝ}
    (hR : 1 ≤ R) (hK : 0 < K) (hM : 0 ≤ M) (hN : 0 ≤ N) (hD : 0 ≤ D)
    (hb : (∫ x in (0:ℝ)..R, |k x-1|) ≤ D)
    (m : Modes R M N a.w η w v) (hk : Continuous k)
    (sensor : Sensor R (2+D) C (weight R k)) (hJ : Joint a η R C K (weight R k) w v) :
    ExactData a η R C K (R * waveRadius (2+D) (amp K (2+D) M N)) k w v := by
  obtain ⟨S,U,hs⟩ := hJ
  let f := arcStart R a.w C w v S (U 0)
  have hf (I : Input) : IntervalIntegrable (f I) volume 0 R :=
    start_integrable hR m.mass m.normalized a.w C (U 0 I) (S I).2
  have hp : 1 ≤ 2+D := by linarith
  have hA : 0 < amp K (2+D) M N := by unfold amp; positivity
  have hC := center_bound hR sensor.size sensor.circle
  have hm := arc_mass hR hM hN (zero_le_one.trans hp) hC m.mass m.normalized a.w S (U 0)
    (fun g h => (hs g h).2 0)
  have hd := arc_diff_mass hR hM hN (zero_le_one.trans hp) hC m.mass m.normalized a.w S (U 0)
    (fun g h => (hs g h).2 0)
  have he := uniform_position hR hk hp hA (fun _ _ => uniform_remainder hR hk hb) f hf hm hd
  have hδ : R * waveRadius (2+D) (amp K (2+D) M N) / R =
      waveRadius (2+D) (amp K (2+D) M N) :=
    mul_div_cancel_left₀ _ (by linarith : R ≠ 0)
  rw [← hδ] at he
  obtain ⟨s,hr,hl⟩ := he.selection
  refine ⟨S,U,s,hs,hl,fun I hi => ?_⟩
  obtain ⟨hb,hz⟩ := hr I hi
  have he := (hs I.1 (I.2 + ((0:ℝ),s I))).1
  refine ⟨hb,(magnitude_adj R I _).trans (by linarith),he.2.2.2.1,hf _,?_⟩
  exact exact_position hR hk (hf (adjust I (s I))) he.2.2.2.2 hz


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.common_turn
#print axioms LengthGrowth.RotatingFront.Rows.Join.uniform_exact
