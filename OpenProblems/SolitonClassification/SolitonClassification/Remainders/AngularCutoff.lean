import SolitonClassification.Remainders.PhysicalPeriodBounds
import SolitonClassification.Decay.Gap

/-! # Separate the angular coefficient from the cutoff radius -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Decay Decay.Track
variable {w α θ τ s t x : ℝ} {z : Track w α θ}

/-- The cutoff radius and the coefficient of the angular correction
are different. This choice tracks the transverse stress. -/
structure Cutoff (z : Track w α θ) (τ : ℝ) : Prop where
  pos : 0<τ
  floor : θ≤τ
  slow : 10^12*w*Radius.B≤g α θ*τ^2

def cost := Decay.N^3*Decay.cubic+10^12*Radius.B
theorem cost_pos : 0<cost := by
  have := Decay.N_pos
  have := Decay.cubic_pos
  have := Radius.B_pos
  unfold cost
  positivity

theorem cutoff_exists (z : Track w α θ) (a : 1≤Decay.N*α) :
    ∃ τ, Cutoff z τ ∧ g α θ*τ^2=cost*w := by
  let τ := √(cost*w/g α θ)
  have k := z.wp
  have p := z.gp
  have i := cost_pos
  have u : 0<τ := by unfold τ;positivity
  have e : g α θ*τ^2=cost*w := by
    rw [show τ^2=cost*w/g α θ from Real.sq_sqrt (by positivity),mul_div_cancel₀ _ p.ne']
  have n := Decay.N_pos
  have t : g α θ≤θ := by
    unfold g
    linarith only [mul_le_mul_of_nonneg_left z.ap1 z.tp.le,z.tp]
  have h : θ≤Decay.N*(θ*α) := by linarith only [mul_le_mul_of_nonneg_left a z.tp.le]
  refine ⟨τ,⟨u,?_,?_⟩,e⟩
  · have j := pow_le_pow_left₀ z.tp.le h 3
    rw [mul_pow Decay.N] at j
    have l : θ^3≤cost*w := by
      unfold cost
      linarith only [j,mul_le_mul_of_nonneg_left z.gap (pow_nonneg n.le 3),mul_pos Radius.B_pos k]
    have b : θ^2≤τ^2 := by
      apply le_of_mul_le_mul_left _ p
      rw [e]
      linarith only [l,mul_le_mul_of_nonneg_right t (sq_nonneg θ)]
    exact (sq_le_sq₀ z.tp.le u.le).mp b
  rw [e]
  unfold cost
  linarith only [show 0<Decay.N^3*Decay.cubic*w by have := Decay.cubic_pos;positivity]

namespace Cutoff
variable (m : Cutoff z τ)
include m

theorem small : g α θ≤τ := by
  unfold g
  linarith only [m.floor,mul_le_mul_of_nonneg_left z.ap1 z.tp.le,z.tp]

theorem tiny : 10^12*w≤g α θ*τ^2 := by
  linarith only [m.slow,mul_le_mul_of_nonneg_left Radius.B_large z.wp.le,z.wp]

theorem zone (l : τ≤z.h s) : z.Zone s := by
  have i := m.pos.trans_le l
  exact ⟨i,by linarith only [pow_le_pow_left₀ m.pos.le l 3,m.slow,
    mul_le_mul_of_nonneg_right m.small (sq_nonneg τ),
    mul_le_mul_of_nonneg_left (z.YB s) z.wp.le,mul_pos z.wp (z.Yp i)]⟩

theorem fast : w≤τ^2 := by
  linarith only [m.tiny,mul_le_mul_of_nonneg_right z.gsmall (sq_nonneg τ),z.wp]
end Cutoff

end

/-! ## Absorb the angular error above the cutoff -/

section
open Decay Decay.Track
variable {w α θ τ s t x : ℝ} {z : Track w α θ}
namespace Cutoff
variable (m : Cutoff z τ)
include m

theorem near (e : τ ≤ z.h s) (l : z.Y s ≤ 200*z.h s) :
    1500*z.remainder s ≤ g α θ*z.Y s^2 := by
  have j := m.zone e
  have i : 10^12*w ≤ g α θ*z.h s^2 := by
    linarith [m.tiny,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m.pos.le e 2) z.gp.le]
  have u : 1500*w*z.Y s ≤ g α θ*z.h s^3 := by
    linarith [mul_le_mul_of_nonneg_right i j.hp.le,mul_le_mul_of_nonneg_left l z.wp.le,
      mul_pos z.wp j.hp]
  rw [remainder,←mul_div_assoc,div_le_iff₀ (pow_pos j.hp 3)]
  linarith [mul_le_mul_of_nonneg_right u (sq_nonneg (z.Y s))]

theorem far (e : τ ≤ z.h s) (l : 200*z.h s ≤ z.Y s) :
    g α θ*(z.weight s*z.angularRate τ s)*z.h s+1500*z.remainder s ≤ 0 := by
  have j := m.zone e
  have u := j.drop m.pos e (by linarith [j.hp])
  have v := mul_le_mul_of_nonneg_left u (z.weight_nn s)
  have b := mul_le_mul_of_nonneg_right (z.weight_large l)
    (mul_nonneg (sq_nonneg τ) j.yp.le)
  have i : z.weight s*z.angularRate τ s*z.h s^4 ≤ -(τ^2*z.Y s^3)/320 := by
    linarith
  apply le_of_mul_le_mul_right _ (pow_pos j.hp 3)
  have r : z.remainder s*z.h s^3=w*z.Y s^3 := div_mul_cancel₀ _ (pow_pos j.hp 3).ne'
  linarith [mul_le_mul_of_nonneg_left i z.gp.le,
    mul_le_mul_of_nonneg_right m.tiny (pow_pos j.yp 3).le,mul_pos z.wp (pow_pos j.yp 3)]

theorem balance (e : τ ≤ z.h s) :
    g α θ*(z.weight s*z.angularRate τ s)*z.h s+1500*z.remainder s ≤ g α θ*z.Y s^2 := by
  rcases le_total (200*z.h s) (z.Y s) with l|l
  · exact (m.far e l).trans (mul_nonneg z.gp.le (sq_nonneg _))
  have j := m.zone e
  linarith [mul_nonpos_of_nonpos_of_nonneg (j.nonpos m.pos e) (mul_pos z.gp j.hp).le,
    m.near e l]
end Cutoff

end

/-! ## A periodic test with strictly negative derivative -/

section
open Decay Decay.Track
variable {w α θ τ s t x : ℝ} {z : Track w α θ}

def test (z : Track w α θ) (τ s : ℝ) := z.W s+g α θ*z.adjust τ s
def rate (z : Track w α θ) (τ s : ℝ) := w*(z.Ws s+g α θ*z.changeRate τ s*z.h s)/z.h s

theorem dtest (z : Track w α θ) (q : 0 < τ) (p : 0 < z.h s) :
    HasDerivAt (test z τ) (rate z τ s) s := by
  apply ((z.dW p).add ((z.dadjust q p).const_mul (g α θ))).congr_deriv
  unfold rate
  field_simp

theorem test_periodic (z : Track w α θ) (τ) : Function.Periodic (test z τ) z.period := by
  intro s
  simp only [test,z.W_periodic s,Track.adjust,Track.angle,Track.J,Track.weight,Track.P,
    Track.num,Quad.val,Track.A,Track.E,Track.U,Track.V,Track.u,z.ph s,z.pY s,z.pk s,z.pv s,z.pF s,z.pG s]

namespace Cutoff
variable {z : Track w α θ} (m : Cutoff z τ)
include m

theorem decrease (e : τ ≤ z.h s) : rate z τ s ≤ -w*g α θ*z.h s := by
  have j := m.zone e
  have v := mul_le_mul_of_nonneg_left (z.weight_rate j.hp τ) z.gp.le
  have d : z.Ws s+g α θ*z.changeRate τ s*z.h s ≤ -g α θ*z.h s^2 := by
    unfold changeRate
    linarith [m.balance e,z.Ws_bound j.hp,mul_nonneg z.gp.le (sq_nonneg (z.Y s)),
      mul_le_mul_of_nonneg_left (z.hh s) z.gp.le]
  rw [rate,div_le_iff₀ j.hp]
  linarith [mul_le_mul_of_nonneg_left d z.wp.le]
theorem strict (e : τ ≤ z.h s) : rate z τ s < 0 :=
  (m.decrease e).trans_lt (by
    have i := mul_pos (mul_pos z.wp z.gp) (m.zone e).hp
    linarith)
end Cutoff

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.cutoff_exists
#print axioms ClosedSimilarity.Limits.Remainders.Cutoff.zone
#print axioms ClosedSimilarity.Limits.Remainders.Cutoff.balance
#print axioms ClosedSimilarity.Limits.Remainders.Cutoff.strict
