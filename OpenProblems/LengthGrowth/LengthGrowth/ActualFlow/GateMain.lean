import LengthGrowth.ActualFlow.GateCorrect

/-! Two prescribed initial observables with a uniform estimate. Solutions
use coordinates consisting of a regular field and two explicit smooth
correction modes. These coordinates keep the length dependence visible. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Matching Quarter Corrector

def Joint (a : Profile) (η R C K : ℝ) (c w v : ℝ → ℝ) : Prop :=
  ∃ (S : Input →L[ℝ] (Fields × Targets)) (U : ℝ → Input →L[ℝ] (Fin 3 → H)),
    ∀ (g : Forcing) (h : Targets),
      SolvedPair a R η C c w v g h (S (g,h)).1 (S (g,h)).2 (fun t => U t (g,h)) ∧
      ∀ t, ‖(S (g,h)).1‖ + ‖U t (g,h)‖ + ‖(S (g,h)).2‖ / Real.sqrt R ≤
        K * (‖g‖ + ‖h‖ / Real.sqrt R)

def multiplier (H₀ A B : ℝ) := (1+2*H₀) * (2 + 2*B + 2*A)

theorem Controller.bound_joint {a : Profile} {R M N η H₀ A B C : ℝ} {c w v : ℝ → ℝ}
    (P : Controller a R η H₀ A B C c w v) (hR : 1 ≤ R) (hω : 0 ≤ a.w)
    (m : Modes R M N a.w η w v) (hH : 0 < H₀) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Joint a η R C (multiplier H₀ A B) c w v := by
  refine ⟨P.map,P.atTime,fun g h => ⟨P.joint hR hω m g h,fun t => ?_⟩⟩
  refine (P.estimate hR hH hA g h t).trans ?_
  rw [multiplier,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- The weight, reference equation and two smooth modes are independent
of the choice of sensor and of both prescribed values. -/
theorem joint_moving_inverse :
    ∃ a : Profile, Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 ∧
      B a.k = 0 ∧ a.k 0 = 0 ∧ deriv (deriv a.k) 0 = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧
        ∀ D : ℝ, 0 ≤ D → ∃ R₀ K M N : ℝ, 1 ≤ R₀ ∧ 0 < K ∧ 0 ≤ M ∧ 0 ≤ N ∧
          ∀ R : ℝ, R₀ ≤ R → ∃ w v : ℝ → ℝ, Modes R M N a.w η w v ∧
            ∀ (c : ℝ → ℝ) (C : ℝ), Sensor R D C c → Joint a η R C K c w v := by
  obtain ⟨a,ha,hω,hw,he,h₀,h₂,hi⟩ := moving_inverse
  obtain ⟨M,N,hM,hN,hm⟩ := two_controls
  refine ⟨a,ha,hω,hw,he,h₀,h₂,fun ε hε => ?_⟩
  obtain ⟨η,r,H₀,hp,hu,hη,hr,hH,hS⟩ := hi ε hε
  refine ⟨η,hp,hu,hη,fun D hD => ?_⟩
  let A := price D M N
  let B₀ := (1+D)*H₀
  have hA : 0 ≤ A := price_nonneg hD hM hN
  have hB : 0 ≤ B₀ := by unfold B₀; positivity
  refine ⟨max r (2*A*B₀),multiplier H₀ A B₀,M,N,hr.trans (le_max_left _ _),
    by unfold multiplier; positivity,hM,hN,fun R hR => ?_⟩
  obtain ⟨hl,hs⟩ := max_le_iff.mp hR
  have h₁ := hr.trans hl
  obtain ⟨w,v,hf,hv,ht⟩ := hm R h₁
  obtain ⟨hf',hv',_⟩ := ht a.w η hω.le (by linarith) hη.le
  have m : Modes R M N a.w η w v := ⟨hf,hv,hf',hv'⟩
  refine ⟨w,v,m,fun c C hc => ?_⟩
  obtain ⟨P⟩ := controller h₁ hω.le hD hM hN hH (hS R hl) m hc hs
  exact P.bound_joint h₁ hω.le m hH hA hB

theorem circle_sensor (R : ℝ) : Sensor R 1 0 (fun x => -Real.cos (R-x)) := by
  refine ⟨by fun_prop,fun x _ => ?_,fun x _ => ?_⟩
  · rw [abs_neg]
    exact Real.abs_cos_le_one _
  · rw [zero_sub]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.joint_moving_inverse
#print axioms LengthGrowth.RotatingFront.Rows.Join.circle_sensor
