import SolitonClassification.Sheets.CellOrigin

/-! # A strictly increasing longitudinal coordinate even at the flat points -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

def travel (s : ℝ) := excess s+s*γ

theorem travel_d (s : ℝ) : HasDerivAt travel (M s^2) s := by
  apply ((excess_d s).add ((hasDerivAt_id' s).mul_const γ)).congr_deriv
  ring

theorem travel_c : Continuous travel :=
  continuous_iff_continuousAt.mpr fun t => (travel_d t).continuousAt

@[simp] theorem travel_zero : travel 0=0 := by simp [travel,excess]

theorem travel_strict : StrictMono travel := by
  have m := monotone_of_deriv_nonneg (f:=travel) (fun t => (travel_d t).differentiableAt)
    (fun t => by rw [(travel_d t).deriv];positivity)
  intro a b i
  by_contra! k
  have z (t : ℝ) (h : t∈Ioo a b) : M t=0 := by
    have r : travel =ᶠ[𝓝 t] fun _ => travel a := by
      filter_upwards [Ioo_mem_nhds h.1 h.2] with x hx
      exact le_antisymm ((m hx.2.le).trans k) (m hx.1.le)
    have y := r.deriv_eq
    rw [(travel_d t).deriv,deriv_const'] at y
    exact sq_eq_zero_iff.mp y
  obtain ⟨t,l,r⟩ := exists_between i
  have e : M =ᶠ[𝓝 t] fun _ => 0 := by filter_upwards [Ioo_mem_nhds l r] using z
  have v := e.deriv_eq
  rw [(M_d t).deriv,deriv_const'] at v
  have w := oval t
  norm_num [z t ⟨l,r⟩,v] at w

theorem travel_odd (s : ℝ) : travel (-s)= -travel s := by
  have d (x : ℝ) : HasDerivAt (fun t => travel (-t)+travel t) 0 x := by
    apply (((travel_d _).comp x (hasDerivAt_id' x).neg).add (travel_d x)).congr_deriv
    simp [(origin_symmetry x).1]
  apply eq_neg_of_add_eq_zero_left
  simpa using is_const_of_deriv_eq_zero (fun y => (d y).differentiableAt)
    (fun y => (d y).deriv) s 0

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.travel_strict
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.travel_odd
