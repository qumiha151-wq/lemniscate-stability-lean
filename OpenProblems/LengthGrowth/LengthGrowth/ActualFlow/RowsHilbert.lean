import LengthGrowth.ActualFlow.RowsDomain
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! The same closed graph in the Hilbert product norm. This keeps the
supremum norm on D available for the original resolvent estimates. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows

def packJet : Jet ≃L[ℂ] PiLp 2 (fun _ : Fin 5 => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 5 => H)).symm

def hilbertDomain : Submodule ℂ (PiLp 2 (fun _ : Fin 5 => H)) :=
  domain.map packJet.toLinearEquiv.toLinearMap

theorem hilbertDomain_closed : IsClosed (hilbertDomain : Set (PiLp 2 (fun _ : Fin 5 => H))) :=
  packJet.toHomeomorph.isClosedMap _ domain_closed

abbrev HD := ↥hilbertDomain

instance : CompleteSpace HD := hilbertDomain_closed.completeSpace_coe

def hilbertJet : D ≃L[ℂ] HD := packJet.submoduleMap domain

theorem hilbertJet_apply (d : D) (i : Fin 5) : (hilbertJet d).val i = d.val i := rfl

theorem hilbertJet_inner (d e : D) :
    inner ℂ (hilbertJet d) (hilbertJet e) = ∑ i : Fin 5, inner ℂ (d.val i) (e.val i) :=
  PiLp.inner_apply (𝕜 := ℂ) (hilbertJet d).val (hilbertJet e).val

theorem hilbertJet_norm_sq (d : D) :
    ‖hilbertJet d‖ ^ 2 = ∑ i : Fin 5, ‖d.val i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ (hilbertJet d).val

theorem norm_le_hilbertJet (d : D) : ‖d‖ ≤ ‖hilbertJet d‖ := by
  change ‖d.val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  exact PiLp.norm_apply_le (hilbertJet d).val i

theorem hilbertJet_norm_le (d : D) : ‖hilbertJet d‖ ≤ Real.sqrt 5 * ‖d‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [hilbertJet_norm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  calc
    _ ≤ ∑ _i : Fin 5, ‖d‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (coord_norm d i) 2
    _ = _ := by simp

#print axioms hilbertDomain_closed
#print axioms hilbertJet
#print axioms hilbertJet_inner
#print axioms norm_le_hilbertJet
#print axioms hilbertJet_norm_le

end LengthGrowth.RotatingFront.Rows
