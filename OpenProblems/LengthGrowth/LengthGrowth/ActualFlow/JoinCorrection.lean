import LengthGrowth.ActualFlow.JoinLead
import LengthGrowth.ActualFlow.JoinNeumann

/-! Correct in a fixed ambient forcing space. Errors may be defined with
any extension past the moving endpoint. Only their restrictions matter
in the resulting projected identity. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

variable {L : ℝ → ℝ} {a w η : ℝ} {A : D →L[ℂ] H}

def assemble (R : Reflect L) (d : Cuts L a w) (c : Chart A η) (r : Chart evenA η) :
    Forcing →L[ℝ] (Time D × Time E) :=
  (c.P.comp (first d)).prod (r.P.comp (second R d))

def size (c : Chart A η) (r : Chart evenA η) : ℝ := 1 + (‖c.P‖ + ‖r.P‖)

theorem size_pos (c : Chart A η) (r : Chart evenA η) : 0 < size c r := by
  unfold size
  positivity

theorem assemble_bound (R : Reflect L) (d : Cuts L a w) (c : Chart A η) (r : Chart evenA η) :
    ‖assemble R d c r‖ ≤ size c r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (size_pos c r).le
  intro g
  rw [Prod.norm_def,max_le_iff]
  constructor
  · exact (c.P.le_opNorm (first d g)).trans (mul_le_mul
      (by unfold size; linarith [norm_nonneg r.P]) (first_norm d g)
      (norm_nonneg _) (size_pos c r).le)
  · exact (r.P.le_opNorm (second R d g)).trans (mul_le_mul
      (by unfold size; linarith [norm_nonneg c.P]) (second_norm R d g)
      (norm_nonneg _) (size_pos c r).le)

abbrev ErrorMap := (Time D × Time E) →L[ℝ] Forcing

def equation (R : Reflect L) (d : Cuts L a w) (A : D →L[ℂ] H) (B : ErrorMap)
    (p : Time D) (q : Time H) (u : Time E) (v : Time H) : Forcing :=
  observe R (lead R d A p q u v + B (p,u))

/-- The correction acts before either half-line solver. Both solutions
therefore retain the time and boundary traces proved for those solvers. -/
theorem correction (R : Reflect L) (d : Cuts L a w) (hL : ∀ t, 1 ≤ L t)
    (c : Chart A η) (r : Chart evenA η) (B : ErrorMap) (hb : ‖B‖ * size c r ≤ 1/2) :
    ∃ S : Forcing →L[ℝ] Forcing, ‖S‖ ≤ 2 ∧ ∀ g : Forcing,
      equation R d A B (c.P (first d (S g))) (c.Q (first d (S g)))
        (r.P (second R d (S g))) (r.Q (second R d (S g))) = observe R g := by
  have hn : ‖B.comp (assemble R d c r)‖ ≤ 1/2 :=
    (B.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left (assemble_bound R d c r)
      (norm_nonneg _)).trans hb)
  obtain ⟨S,hs,he,_⟩ := correct _ hn
  refine ⟨S,hs,fun g => ?_⟩
  rw [equation,lead_exact R d hL,map_add,observe_idem]
  have e := congrArg (observe R) (he g)
  rw [map_add] at e
  exact e

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.correction
