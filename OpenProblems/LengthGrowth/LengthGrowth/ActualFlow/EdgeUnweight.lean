import LengthGrowth.ActualFlow.EdgeResponse

/-! Recover the unshifted weak equation on the two charts. The norm
of each output map is taken on the whole time axis before restriction. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Edge
set_option maxHeartbeats 750000

open scoped ContDiff
variable {V : Submodule ℂ Jet} {A : V →L[ℂ] H} {η : ℝ} {g : Forcing}
  {p : Time V} {q : Time H}

def unshift {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (η : ℝ) (p : Time X) (t : ℝ) : X := Real.exp (-η*t) • p t

theorem Response.physical (h : Response A η g p q) :
    Weak (fun t => (unshift η p t).val 0) (unshift η q) ∧
    (∀ᵐ t ∂half, unshift η q t = Real.exp (-η*t) • g t + A (unshift η p t)) ∧
    (∀ᵐ t ∂half, ∀ i : Fin 5, realH ((unshift η p t).val i) = (unshift η p t).val i) ∧
    (∃ (hu : MemLp (fun t => Real.exp (η*t) • unshift η p t) 2 half)
       (hv : MemLp (fun t => Real.exp (η*t) • unshift η q t) 2 half),
      ‖hu.toLp _‖ + ‖hv.toLp _‖ ≤ ‖p‖ + ‖q‖) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact unweight_weak η q (fun t => (p t).val 0) (Lp.memLp q)
      ((readJet V 0).comp_memLp' (Lp.memLp p)) h.weak
  · filter_upwards [ae_restrict_of_ae h.rhs,half_pos] with t he ht
    unfold unshift
    rw [he,data,indicator_of_mem (show t ∈ Ioi 0 from ht),smul_add,A.map_smul_of_tower]
  · filter_upwards [ae_restrict_of_ae h.real] with t ht
    intro i
    change realH (Real.exp (-η*t) • (p t).val i) = Real.exp (-η*t) • (p t).val i
    rw [map_smul,ht]
  · obtain ⟨hu,h₁⟩ := weighted_restriction η (Lp.memLp p)
    obtain ⟨hv,h₂⟩ := weighted_restriction η (Lp.memLp q)
    rw [Lp.toLp_coeFn] at h₁ h₂
    exact ⟨hu,hv,add_le_add h₁ h₂⟩

theorem Solves.estimate (h : Solves A η) :
    ∃ (P : Forcing →L[ℝ] Time V) (Q : Forcing →L[ℝ] Time H) (C : ℝ), 0 < C ∧
      (∀ g, ‖P g‖ + ‖Q g‖ ≤ C * ‖g‖) ∧
      ∀ g : Forcing, (∀ᵐ t ∂half, realH (g t) = g t) → Response A η g (P g) (Q g) := by
  obtain ⟨P,Q,h⟩ := h
  refine ⟨P,Q,1+(‖P‖+‖Q‖),by positivity,fun g => ?_,h⟩
  rw [add_mul,add_mul]
  exact (add_le_add (P.le_opNorm g) (Q.le_opNorm g)).trans
    (le_add_of_nonneg_left (by positivity))

end LengthGrowth.RotatingFront.Rows.Edge

#print axioms LengthGrowth.RotatingFront.Rows.Edge.Response.physical
#print axioms LengthGrowth.RotatingFront.Rows.Edge.Solves.estimate
