import SolitonClassification.Limits.PhysicalStress

/-! # Register the reconstructed solutions in the physical classification -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace ArcData
variable (r : ArcData)

def profile {n : ℕ} (i : 0<n) (j : spin (n*r.turn)=1) : Profile where
  c := r.closed i j
  a := 1
  b := 0
  o := (r.max_exists i j).choose
  law s := by rw [r.equation];ring
  normalized := Or.inr rfl
  varies := r.k_varies
  peak := (r.max_exists i j).choose_spec

theorem peak_le {n : ℕ} (i : 0<n) (j : spin (n*r.turn)=1) :
    r.A^2≤(r.profile i j).H := by
  have k := (r.profile i j).peak 0
  change Radius.stress (r.closed i j) 0≤_ at k
  rw [r.section_stress] at k
  exact k

theorem projection_step (s : ℝ) :
    r.curve (s+r.length)*conj (r.tangent (s+r.length))=
      r.curve s*conj (r.tangent s) := by
  have k : spin r.turn*conj (spin r.turn)=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,spin_unit,one_pow,Complex.ofReal_one]
  rw [r.curve_step,r.tangent_step,map_mul,mul_mul_mul_comm,k,one_mul]

theorem supports {n : ℕ} (i : 0<n) (j : spin (n*r.turn)=1) (s : ℝ) :
    ((r.closed i j).tangentSupport s:ℂ)+((r.closed i j).normalSupport s:ℂ)*Complex.I=
      r.curve s*conj (r.tangent s) := by
  apply Complex.ext <;> simp [ClosedUnitFrenetCurve.tangentSupport,
    ClosedUnitFrenetCurve.normalSupport,closed]

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.peak_le
#print axioms ClosedSimilarity.Limits.Branch.ArcData.projection_step
#print axioms ClosedSimilarity.Limits.Branch.ArcData.supports
