import SolitonClassification.NearSixfoldContinuity
import SolitonClassification.RationalSeamClosure

/-! All locally selected shooting roots near the angle π/6. The position
closes exactly at rational angles relative to π. For a reduced fraction one
gets the full period group, total turning, and the exact simple zero count. -/
noncomputable section
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
open Set SolitonClassification.Rotating

theorem local_closure_classification (θ : SeamInterval) :
    (∃H>0,Function.Periodic (rotatingX (seed (seamBranch θ))) H ∧
      Function.Periodic (rotatingY (seed (seamBranch θ))) H) ↔
        ∃r : ℚ,(r:ℝ)=θ.1/Real.pi :=
  positive_period_iff_rational_seam (seamBranch_spec θ).1 (seamBranch_spec θ).2.1

def primitiveFlow (u : Triple) (p q : ℕ) : Prop :=
  physicalReturn u q (p:ℤ) ∧
  (∀H : ℝ,(Function.Periodic (rotatingX (seed u)) H ∧ Function.Periodic (rotatingY (seed u)) H) ↔
    ∃j : ℤ,H=(j:ℝ)*((q:ℝ)*(2*u 2))) ∧
  {s : ℝ | s∈Ico 0 ((q:ℝ)*(2*u 2)) ∧ rotatingK (seed u) s=0}.ncard=2*q ∧
  ∀s∈Ico 0 ((q:ℝ)*(2*u 2)),rotatingK (seed u) s=0 → deriv (rotatingK (seed u)) s≠0

theorem primitive_seam_family {p q : ℕ} (hq : 0<q) (cop : p.Coprime q)
    (w : |seamAngle p q-Real.pi/6|≤seamRadius) :
    primitiveFlow (seamBranch ⟨seamAngle p q,w⟩) p q := by
  let z : SeamInterval := ⟨seamAngle p q,w⟩
  obtain ⟨u,hu,root,unique,flow⟩:=rational_seam_flow hq w
  have hu' : u=seamBranch z := (seamBranch_spec z).2.2 u hu root
  have hol : (q:ℝ)*(2*seamAngle p q)=(p:ℝ)*(2*Real.pi) := by
    unfold seamAngle;field_simp
  change primitiveFlow (seamBranch z) p q
  rw [←hu']
  exact ⟨flow,position_periods_of_rational_seam hu root cop hol,curvature_on_reflected_pairs hu root q⟩

theorem same_turn_multiple_shapes (N lower : ℕ) :
    ∃p≥lower,Nat.Prime p ∧ ∀j∈Icc 1 N,∃u∈box,
      residual (seamAngle p (6*p+j)) u=0 ∧ primitiveFlow u p (6*p+j) := by
  obtain ⟨p,hp,prime,all⟩:=many_reduced_offsets N lower
  refine ⟨p,hp,prime,?_⟩
  intro j hj
  obtain ⟨cop,hw⟩:=all j hj
  let z : SeamInterval := ⟨seamAngle p (6*p+j),hw⟩
  exact ⟨seamBranch z,(seamBranch_spec z).1,(seamBranch_spec z).2.1,
    primitive_seam_family (by have:=prime.pos;omega) cop hw⟩

theorem two_primitive_shapes_per_large_turn (p : ℕ) (hp : 1000000≤p) :
    ∀q∈({6*p-1,6*p+1}:Set ℕ),∃u∈box,primitiveFlow u p q := by
  intro q hq
  obtain ⟨u,hu,root,_,_⟩:=both_offsets p hp q hq
  have eq : q=6*p-1 ∨ q=6*p+1 := hq
  have pos : 0<q := by omega
  have w : |seamAngle p q-Real.pi/6|≤seamRadius := by
    apply unit_offset_window (by omega)
    rcases eq with rfl|rfl
    · rw [Nat.cast_sub (by omega : 1≤6*p)];push_cast;norm_num
    · push_cast;norm_num
  have cop : p.Coprime q := by
    rcases eq with rfl|rfl
    · rw [show 6*p-1=5*p+(p-1) by omega,Nat.coprime_mul_right_add_right,
        Nat.coprime_self_sub_right (by omega : 1≤p)]
      exact Nat.coprime_one_right _
    · simp
  exact ⟨seamBranch ⟨_,w⟩,(seamBranch_spec _).1,primitive_seam_family pos cop w⟩

#print axioms local_closure_classification
#print axioms primitive_seam_family
#print axioms same_turn_multiple_shapes
#print axioms two_primitive_shapes_per_large_turn
end ClosedSimilarity.AxisReturn.Sixfold.Tape
