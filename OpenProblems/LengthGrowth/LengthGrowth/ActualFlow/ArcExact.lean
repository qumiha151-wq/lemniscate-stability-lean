import LengthGrowth.ActualFlow.ArcSmall

/-! Solve the exact nonlinear initial position problem while retaining
a linear parametrization of the solutions of the reference evolution. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Matching Quarter Corrector

def ExactData (a : Profile) (η R C K ρ : ℝ) (k w v : ℝ → ℝ) : Prop :=
  ∃ (S : Input →L[ℝ] (Fields × Targets)) (U : ℝ → Input →L[ℝ] (Fin 3 → H))
      (s : Input → ℝ),
    (∀ (g : Forcing) (h : Targets),
      SolvedPair a R η C (weight R k) w v g h (S (g,h)).1 (S (g,h)).2 (fun t => U t (g,h)) ∧
      ∀ t, ‖(S (g,h)).1‖ + ‖U t (g,h)‖ + ‖(S (g,h)).2‖ / Real.sqrt R ≤
        K * (‖g‖ + ‖h‖ / Real.sqrt R)) ∧
    (∀ I J, Admissible R ρ I → Admissible R ρ J →
      |s I - s J| ≤ magnitude R (I-J)) ∧
    ∀ I, Admissible R ρ I →
      let J := adjust I (s I)
      let f := arcStart R a.w C w v S (U 0) J
      |s I| ≤ magnitude R I ∧ magnitude R J ≤ 2 * magnitude R I ∧
      Controlled a R η C w v I.1 (S J).1 (S J).2 ∧
      IntervalIntegrable f volume 0 R ∧
      (∫ x in (0:ℝ)..R, (k+f) x) = (∫ x in (0:ℝ)..R, k x) + I.2.1 ∧
      position R (k+f) = position R k + I.2.2

theorem joint_exact {a : Profile} {η R C K M N D : ℝ} {k w v : ℝ → ℝ}
    (hR : 1 ≤ R) (hK : 0 < K) (hM : 0 ≤ M) (hN : 0 ≤ N) (hD : 0 ≤ D)
    (m : Modes R M N a.w η w v) (hk : Continuous k)
    (sensor : Sensor R D C (weight R k)) (hJ : Joint a η R C K (weight R k) w v) :
    ExactData a η R C K (radius (amp K D M N)) k w v := by
  obtain ⟨S,U,hs⟩ := hJ
  let f := arcStart R a.w C w v S (U 0)
  have hf (I : Input) : IntervalIntegrable (f I) volume 0 R :=
    start_integrable hR m.mass m.normalized a.w C (U 0 I) (S I).2
  have hA : 0 < amp K D M N := by unfold amp; positivity
  have hC := center_bound hR sensor.size sensor.circle
  have hm := arc_mass hR hM hN hD hC m.mass m.normalized a.w S (U 0)
    (fun g h => (hs g h).2 0)
  have hd := arc_diff_mass hR hM hN hD hC m.mass m.normalized a.w S (U 0)
    (fun g h => (hs g h).2 0)
  obtain ⟨s,hr,hl⟩ := (small_position hR hk hA f hf hm hd).selection
  refine ⟨S,U,s,hs,hl,fun I hi => ?_⟩
  obtain ⟨hb,hz⟩ := hr I hi
  have he := (hs I.1 (I.2 + ((0:ℝ),s I))).1
  refine ⟨hb,(magnitude_adj R I _).trans (by linarith),he.2.2.2.1,hf _,?_⟩
  exact exact_position hR hk (hf (adjust I (s I))) he.2.2.2.2 hz


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.joint_exact
