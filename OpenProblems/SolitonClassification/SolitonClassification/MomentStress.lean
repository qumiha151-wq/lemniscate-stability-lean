import SolitonClassification.MomentAmplitude

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- A single cubic polynomial controlling the elastic stress.
The same expression is used over the rationals and over the reals. -/
def amplitude {A : Type*} [CommRing A] (M : A) := 1+48*M^2+(1+16*M^2)*M

namespace Marked

variable {m : Marked} {M D : ℝ}

theorem kv_rate (m : Marked) (s : ℝ) :
    HasDerivAt (fun r => m.curve.k r*m.curve.v r)
      (m.loadSq s - 3*m.curve.k s^4/4 - m.curve.k s*m.across s) s := by
  apply ((m.curve.dk s).mul (m.v_rate s)).congr_deriv
  unfold loadSq
  ring

theorem Peak.low (e : m.Peak D) (h : m.Anchored) (hl : m.curve.period≤M) :
    ∃ s, m.loadSq s ≤ 48*D*M^2 := by
  have per : Function.Periodic
      (fun r => m.curve.k r*m.curve.v r+3*D*m.budget r) m.curve.period := by
    intro r
    simp only [m.curve.periodic_k r,m.curve.periodic_v r,m.budget_period r]
  obtain ⟨s,a⟩ := cycle_zero m.curve.period_pos per
    (fun r => (m.kv_rate r).add ((budget_rate h r).const_mul (3*D)))
  have d : 0 ≤ D := zero_le_one.trans e.one
  have z := mul_le_mul_of_nonneg_left (budget_lower h hl s) d
  have p := mul_le_mul_of_nonneg_right (e.k s) (sq_nonneg (m.curve.k s))
  have f := mul_le_mul_of_nonneg_right e.one (sq_nonneg (m.curve.k s))
  have g := mul_le_mul_of_nonneg_right e.one (sq_nonneg (m.across s))
  refine ⟨s,?_⟩
  linarith only [a,z,p,f,g,sq_nonneg (m.curve.k s-m.across s),
    sq_nonneg (m.curve.k s),sq_nonneg (m.across s)]

theorem Peak.upper (e : m.Peak D) (h : m.Anchored) (hl : m.curve.period≤M) :
    D ≤ amplitude M := by
  obtain ⟨s,q⟩ := e.max
  obtain ⟨t,b⟩ := e.low h hl
  have d : 0<D := zero_lt_one.trans_le e.one
  apply le_of_mul_le_mul_left _ d
  unfold amplitude
  linarith only [e.one,q,b,e.spread h hl s t]

/-- Bounds depending only on length. The angular velocity is arbitrary. -/
theorem stress_bound (h : m.Anchored) (hl : m.curve.period≤M) :
    1≤amplitude M ∧ ∀ t, |m.curve.v t|≤amplitude M ∧
      m.curve.k t^2≤2*amplitude M ∧ |m.curve.k t|≤2*amplitude M := by
  obtain ⟨D,e⟩ := m.peak_exists
  have a := e.upper h hl
  have b := e.one.trans a
  refine ⟨b,fun t => ⟨(e.v t).trans a, (e.k t).trans (by linarith),?_⟩⟩
  rw [abs_le]
  constructor <;> nlinarith only [b,e.k t,a,sq_nonneg (m.curve.k t-1),
    sq_nonneg (m.curve.k t+1)]

theorem reciprocal (h : m.Anchored) (hl : m.curve.period≤M) :
    m.curve.period⁻¹ ≤ 2*amplitude M := by
  obtain ⟨s,z⟩ := cycle_zero m.curve.period_pos m.curve.periodic_x m.curve.dx
  obtain ⟨a,b⟩ := stress_bound h hl
  have r : 0≤2*amplitude M := by linarith
  have g (u) : |-m.curve.k u*m.curve.ty u|≤2*amplitude M := by
    rw [abs_mul,abs_neg]
    simpa using mul_le_mul (b u).2.2 (m.unit_bounds u).2 (abs_nonneg _) r
  have d := cycle_spread m.curve.period_pos m.curve.periodic_tx m.curve.dtx r g 0 s
  rw [h.tx,z,sub_zero,abs_one] at d
  rw [←one_div]
  exact (div_le_iff₀ m.curve.period_pos).mpr d

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Marked.Peak.low
#print axioms ClosedSimilarity.ShapeMoments.Marked.stress_bound
#print axioms ClosedSimilarity.ShapeMoments.Marked.reciprocal
