import SolitonClassification.Transverse.IncomingUniqueness

/-! # A positive launch selects the incoming sign at every earlier time -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

open GlobalSupport FrozenStress

theorem total_d (z : Orbit) (x : ℝ) :
    HasDerivAt (total z) (z.v x+(-z.k x^3/2+z.f x)+z.k x*z.g x) x := by
  apply (((z.dk x).add (z.dv x)).add (z.f_hasDerivAt x)).congr_deriv
  unfold Orbit.f
  ring

theorem total_c (z : Orbit) : Continuous (total z) :=
  continuous_iff_continuousAt.mpr fun x => (total_d z x).continuousAt

theorem frozen_recover (z : Orbit) (s : ℝ) :
    frozenPoint z 0 = solution 0 (frozenPoint z s) (-s) := by
  simpa using frozen_shift z s (-s)

namespace LaunchData
variable {q : ℝ} {a b : Phase} (d : LaunchData q a)

theorem origin : frozenPoint d.orbit 0 = a := by
  funext i
  fin_cases i <;> simp [frozenPoint,orbit,solution_zero]

include d in
theorem unique (e : LaunchData q b) : a=b := by
  have l := same_past (z:=d.orbit) (y:=e.orbit) (s:=0) (t:=0)
    (fun _ => d.small) (fun _ => e.small) (d.initial.trans e.initial.symm)
  rwa [d.origin,e.origin] at l

theorem nonzero {t : ℝ} (i : t ≤ 0) : total d.orbit t ≠ 0 := by
  intro h
  have u : ∀ s ≤ t, Quiet d.orbit s := fun _ j => d.small (j.trans i)
  have v : ∀ s ≤ t, Quiet still s := fun _ _ => by norm_num [Quiet,still,Orbit.f,Orbit.g]
  have g := same_past u v (h.trans (show 0 = total still t by simp [still,total,Orbit.f]))
  have r := frozen_recover d.orbit t
  rw [g,← frozen_recover,d.origin] at r
  have f := d.section_eq
  rw [r] at f
  exact d.positive.ne (by simpa [still,frozenPoint] using f)

theorem total_pos {t : ℝ} (i : t ≤ 0) : 0 < total d.orbit t := by
  by_contra! h
  have u : 0 ≤ total d.orbit 0 := d.positive.le.trans_eq d.initial.symm
  obtain ⟨x,j,k⟩ := intermediate_value_Icc i (total_c d.orbit).continuousOn
    (show (0:ℝ) ∈ Icc (total d.orbit t) (total d.orbit 0) from ⟨h,u⟩)
  exact d.nonzero j.2 k

theorem signs {t : ℝ} (i : t ≤ 0) : 0 < d.orbit.k t ∧ 0 < d.orbit.v t ∧ 0 < d.orbit.f t :=
  cone_order (Quiet.positive_form (fun _ => d.small) i) (d.total_pos i)

end LaunchData

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.LaunchData.unique
#print axioms ClosedSimilarity.Limits.Ray.LaunchData.signs
