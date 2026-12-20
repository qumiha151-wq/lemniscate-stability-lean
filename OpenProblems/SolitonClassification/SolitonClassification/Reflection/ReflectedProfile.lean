import SolitonClassification.Reflection.StressReturn

/-! # Physical closed profiles with one marked maximum and a support period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Journey
variable (p : Journey)

def profile {n : ℕ} (i : 0<n) (j : spin (n*p.turn)=1) : Profile where
  c := p.closed i j
  a := 1
  b := 0
  o := (p.max_exists i j).choose
  law s := by rw [p.equation];ring
  normalized := Or.inr rfl
  varies := p.k_varies
  peak := (p.max_exists i j).choose_spec

theorem peak_le {n : ℕ} (i : 0<n) (j : spin (n*p.turn)=1) :
    p.R^2≤(p.profile i j).H := by
  have k := (p.profile i j).peak 0
  change Radius.stress (p.closed i j) 0≤_ at k
  rw [p.section_stress] at k
  exact k

theorem projection_step (s : ℝ) :
    p.curve (s+p.length)*conj (p.tangent (s+p.length))=
      p.curve s*conj (p.tangent s) := by
  have k : spin p.turn*conj (spin p.turn)=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,spin_unit,one_pow,Complex.ofReal_one]
  rw [p.curve_step,p.tangent_step,map_mul,mul_mul_mul_comm,k,one_mul]

theorem supports {n : ℕ} (i : 0<n) (j : spin (n*p.turn)=1) (s : ℝ) :
    ((p.closed i j).tangentSupport s:ℂ)+((p.closed i j).normalSupport s:ℂ)*Complex.I=
      p.curve s*conj (p.tangent s) := by
  apply Complex.ext <;> simp [ClosedUnitFrenetCurve.tangentSupport,
    ClosedUnitFrenetCurve.normalSupport,closed]

theorem support_period {n : ℕ} (i : 0<n) (j : spin (n*p.turn)=1) :
    (p.profile i j).SupportLap (p.length/(p.profile i j).A) := by
  have b (t : ℝ) := p.projection_step t
  have w (t : ℝ) := (p.supports i j _).trans ((b t).trans (p.supports i j _).symm)
  have a := (p.profile i j).Ap
  constructor
  · exact div_pos p.length_pos a
  · rw [mul_div_cancel₀ _ a.ne'];exact p.k_step
  · rw [mul_div_cancel₀ _ a.ne'];exact p.v_step
  · rw [mul_div_cancel₀ _ a.ne']
    intro s
    simpa using! congrArg Complex.im (w s)
  rw [mul_div_cancel₀ _ a.ne']
  intro s
  simpa using! congrArg Complex.re (w s)

theorem profile_X {n : ℕ} (i : 0<n) (j : spin (n*p.turn)=1) :
    (p.profile i j).X=p.curve := by
  funext t
  exact Complex.re_add_im _

theorem lap_turn {n : ℕ} (i : 0<n) (j : spin (n*p.turn)=1) :
    (p.profile i j).totalTurn (p.length/(p.profile i j).A)=p.turn := by
  rw [Profile.totalTurn,mul_div_cancel₀ _ (p.profile i j).Ap.ne']
  simpa only [Nat.cast_one,one_mul] using! p.total 1

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.profile
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.support_period
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.profile_X
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.lap_turn
