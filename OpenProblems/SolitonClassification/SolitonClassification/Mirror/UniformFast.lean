import SolitonClassification.Mirror.TraceClock

/-! # Uniform control of every fast phase using only the relative stress floor -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

def boxRadius (δ : ℝ) := 2*Exponential.Circuit.universal/√δ

theorem inside_box {δ : ℝ} (d : 0<δ) {p : Profile} (v : δ≤p.minimumStress)
    (g : p.slow.Chart) (t : ℝ) :
    |(Profile.viewArc g).x t|≤boxRadius δ ∧ |(Profile.viewArc g).y t|≤boxRadius δ := by
  obtain ⟨_,_,_,r⟩ := p.least_stress
  have u := Real.sqrt_le_sqrt (v.trans (r t))
  have a := p.circuit.load_bounds (x:=t) (by rw [p.circuit_w];exact g.live _)
  rw [p.circuit_along,p.circuit_across] at a
  have b := Exponential.Circuit.universal_large
  have h : 0<Exponential.Circuit.universal := by linarith
  rw [Profile.view_x,Profile.view_y,abs_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),boxRadius]
  constructor
  · exact div_le_div₀ (by positivity) a.1 (Real.sqrt_pos.mpr d) u
  exact div_le_div₀ (by positivity) a.2 (Real.sqrt_pos.mpr d) u

theorem fast_bound (δ : ℝ) :
    ∃ C : ℝ, ∀ (p : Profile), 0<δ → δ≤p.minimumStress → ∀ (g : p.slow.Chart) (t : ℝ),
    ‖fast ((Profile.viewArc g).x t) ((Profile.viewArc g).y t)‖≤C := by
  let R := boxRadius δ
  have c : Continuous (fun x : ℝ × ℝ => fast x.1 x.2) := by unfold fast L;fun_prop
  obtain ⟨C,l⟩ := (isCompact_Icc (a:=(-R,-R)) (b:=(R,R))).exists_bound_of_continuousOn
    c.continuousOn
  refine ⟨C,fun p d v g t => ?_⟩
  obtain ⟨i,j⟩ := inside_box d v g t
  exact l ((Profile.viewArc g).x t,(Profile.viewArc g).y t)
    ⟨⟨(abs_le.mp i).1,(abs_le.mp j).1⟩,⟨(abs_le.mp i).2,(abs_le.mp j).2⟩⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.inside_box
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.fast_bound
