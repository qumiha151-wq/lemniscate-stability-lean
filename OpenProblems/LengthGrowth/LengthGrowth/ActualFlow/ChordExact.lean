import LengthGrowth.ActualFlow.ChordSym
import LengthGrowth.ActualFlow.ChordSensor
import LengthGrowth.ActualFlow.WaveExact

/-! Use the geometric remainder estimate directly at L¹ regularity. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Matching Quarter Corrector
variable {R A D : ℝ} {k : ℝ → ℝ}

theorem disk_position (hR : 1 ≤ R) (hk : IntervalIntegrable k volume 0 R) (hD : 2 ≤ D)
    (hdisk : InDisk R D k) (hA : 0 < A)
    (f : Input → ℝ → ℝ) (hf : ∀ I, IntervalIntegrable (f I) volume 0 R)
    (hb : ∀ I, massNorm R (f I) ≤ A * magnitude R I)
    (hd : ∀ I J, massNorm R (f I - f J) ≤ A * magnitude R (I-J)) :
    SmallError R (waveRadius (D/2) A) (fun I => remainder R k (f I)) := by
  have hp : 0 ≤ D := by linarith
  apply wave_error (show 1 ≤ D/2 by linarith) hA
  · have h₀ : massNorm R (f 0) = 0 :=
      le_antisymm (by simpa [magnitude] using hb 0) (mass_nonneg hR _)
    have e := chord_quadratic hR hk hp hdisk (hf 0)
    rw [h₀,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at e
    exact abs_nonpos_iff.mp e
  · intro I J
    have hn : 0 ≤ D/2 := by positivity
    have hz := mul_nonneg hn (add_nonneg (mass_nonneg hR (f I)) (mass_nonneg hR (f J)))
    exact (chord_symmetric hR hk hp hdisk (hf I) (hf J)).trans
      ((mul_le_mul_of_nonneg_left (hd I J) hz).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (hb I) (hb J)) hn)
          (mul_nonneg hA.le (magnitude_nonneg _ _))))

theorem integral_exact_position (hR : 1 ≤ R) (hk : IntervalIntegrable k volume 0 R) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 R) {h : Targets} {s : ℝ}
    (he : observables R (weight R k) f = h + ((0:ℝ),s))
    (hs : s + remainder R k f = 0) :
    (∫ x in (0:ℝ)..R, (k+f) x) = (∫ x in (0:ℝ)..R, k x) + h.1 ∧
    position R (k+f) = position R k + h.2 := by
  have h₀ : (∫ x in (0:ℝ)..R, f x) = h.1 + 0 := congrArg Prod.fst he
  have h₁ : (∫ x in (0:ℝ)..R, weight R k x * f x) = h.2 + s := congrArg Prod.snd he
  constructor
  · simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add hk hf,h₀,add_zero]
  · rw [expand_integrable hR hk hf,h₁]
    linarith

theorem disk_exact {a : Profile} {η R C K M N D : ℝ} {k w v : ℝ → ℝ}
    (hR : 1 ≤ R) (hK : 0 < K) (hM : 0 ≤ M) (hN : 0 ≤ N) (hD : 2 ≤ D)
    (hb : InDisk R D k)
    (m : Modes R M N a.w η w v) (hk : IntervalIntegrable k volume 0 R)
    (sensor : Sensor R D C (weight R k)) (hJ : Joint a η R C K (weight R k) w v) :
    ExactData a η R C K (R * waveRadius (D/2) (amp K D M N)) k w v := by
  obtain ⟨S,U,hs⟩ := hJ
  let f := arcStart R a.w C w v S (U 0)
  have hf (I : Input) : IntervalIntegrable (f I) volume 0 R :=
    start_integrable hR m.mass m.normalized a.w C (U 0 I) (S I).2
  have hp : 1 ≤ D := by linarith
  have hA : 0 < amp K D M N := by unfold amp; positivity
  have hC := center_bound hR sensor.size sensor.circle
  have hm := arc_mass hR hM hN (zero_le_one.trans hp) hC m.mass m.normalized a.w S (U 0)
    (fun g h => (hs g h).2 0)
  have hd := arc_diff_mass hR hM hN (zero_le_one.trans hp) hC m.mass m.normalized a.w S (U 0)
    (fun g h => (hs g h).2 0)
  have he := disk_position hR hk hD hb hA f hf hm hd
  have hδ : R * waveRadius (D/2) (amp K D M N) / R =
      waveRadius (D/2) (amp K D M N) :=
    mul_div_cancel_left₀ _ (by linarith : R ≠ 0)
  rw [← hδ] at he
  obtain ⟨s,hr,hl⟩ := he.selection
  refine ⟨S,U,s,hs,hl,fun I hi => ?_⟩
  obtain ⟨hb,hz⟩ := hr I hi
  have he := (hs I.1 (I.2 + ((0:ℝ),s I))).1
  refine ⟨hb,(magnitude_adj R I _).trans (by linarith),he.2.2.2.1,hf _,?_⟩
  exact integral_exact_position hR hk (hf (adjust I (s I))) he.2.2.2.2 hz


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.disk_exact
