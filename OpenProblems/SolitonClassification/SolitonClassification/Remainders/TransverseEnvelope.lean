import SolitonClassification.Remainders.AngularCutoff

/-! # Transfer a boundary estimate to the entire support period -/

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
namespace Cutoff
variable (m : Cutoff z τ)
include m

omit m in
theorem adjust_le (z : Track w α θ) (s τ : ℝ) : |z.adjust τ s|≤2*Radius.B^2 := by
  have v := Pitch.product_bound (z.weight_bound s) (z.angle_le τ s)
  unfold Track.adjust
  linarith only [v,pow_le_pow_left₀ (z.Ynn s) (z.YB s) 2]

theorem boundary (e : z.h s=τ) : |test z τ s|≤10*τ*Radius.B^2 := by
  have l := (m.zone e.ge).W_bound
  rw [e] at l
  have d : z.Y s≤Radius.B^2 := (z.YB s).trans (by nlinarith only [Radius.B_large])
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos z.gp]
  linarith only [l,mul_le_mul_of_nonneg_left (adjust_le z s τ) z.gp.le,
    mul_le_mul_of_nonneg_left d m.pos.le,mul_le_mul_of_nonneg_right m.small (sq_nonneg Radius.B)]

theorem envelope (l : τ ≤ z.h s) : |test z τ s| ≤ 10*τ*Radius.B^2 := by
  have d (x) (h : τ ≤ z.h x) := dtest z m.pos (m.zone h).hp
  have j (x) (h : τ < z.h x) := (m.strict h.le).ne
  rw [abs_le]
  constructor
  · apply neg_le.mp
    exact edge z.pos z.hcont z.ph (f:=fun y => -test z τ y)
      (f':=fun y => -rate z τ y) (fun y => by simp only [test_periodic z τ y])
      (fun y a => (d y a).neg) (fun y a => neg_ne_zero.mpr (j y a))
      (fun y a => (neg_le_abs _).trans (m.boundary a)) l
  exact edge z.pos z.hcont z.ph (test_periodic z τ) d j
    (fun y a => (le_abs_self _).trans (m.boundary a)) l

theorem angular_le (l : τ≤z.h s) : |z.angular s|≤16*τ*Radius.B^2 := by
  have v := m.envelope l
  have h := (m.zone l).Q_bound
  have a : z.h s*z.Y s≤Radius.B^2 :=
    (mul_le_mul (z.hY s) le_rfl (z.Ynn s) (z.Ynn s)).trans
    (by rw [←sq];exact pow_le_pow_left₀ (z.Ynn s) (z.YB s) 2)
  have b : |θ/100|≤τ := by
    rw [abs_div,abs_of_pos z.tp,abs_of_pos (by norm_num : (0:ℝ)<100)]
    linarith only [m.floor,z.tp]
  have u := Pitch.product_bound b (show |z.Q s|≤4*Radius.B^2 by linarith only [a,h])
  have q : |g α θ*z.adjust τ s|≤τ*(2*Radius.B^2) :=
    Pitch.product_bound (by rw [abs_of_pos z.gp];exact m.small) (adjust_le z s τ)
  unfold test W at v
  rw [abs_le] at v q u ⊢
  constructor <;> linarith only [v,q,u]
end Cutoff

end

/-! ## Remove the angular correctors including at stress zeros -/

section
open Decay Decay.Track
variable {w α θ τ s t x : ℝ} {z : Track w α θ}
namespace Cutoff
variable (m : Cutoff z τ)
include m

theorem centre (l : τ≤z.h s) : |w*z.M s|≤96*τ*z.h s*Radius.B^2 := by
  have j := (m.zone l).hp
  have a := (z.M_le j).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (z.Ynn s) (z.YB s) 2) (by norm_num))
  have b : w≤τ*z.h s^2 := by
    linarith only [m.tiny,mul_le_mul_of_nonneg_right m.small (sq_nonneg τ),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m.pos.le l 2) m.pos.le,z.wp]
  apply le_of_mul_le_mul_right _ j
  rw [abs_mul,abs_of_pos z.wp]
  linarith only [mul_le_mul_of_nonneg_left a z.wp.le,
    mul_le_mul_of_nonneg_right b (sq_nonneg Radius.B)]

theorem curvature (l : τ≤z.h s) : |(θ^2+α^2)*(w*z.k s)|≤2*τ*z.h s*Radius.B^2 := by
  have h : w≤τ := m.fast.trans (by nlinarith only [m.pos,l,z.h1 s])
  have a : |w*z.k s|≤τ*(2*z.h s) :=
    Pitch.product_bound (by rw [abs_of_pos z.wp];exact h) (z.k_le s)
  apply (Pitch.product_bound z.sum_sq a).trans
  linarith only [mul_le_mul_of_nonneg_left (by nlinarith only [Radius.B_large] :
    1≤Radius.B^2) (mul_pos m.pos (m.zone l).hp).le]

theorem impulse (s : ℝ) :
    |θ*z.A s+α*z.E s|≤114*τ*z.h s*Radius.B^2 := by
  rcases le_total τ (z.h s) with l|l
  · have e : θ*z.A s+α*z.E s=z.angular s*z.h s+w*z.M s+(θ^2+α^2)*(w*z.k s) := by
      rw [Track.angular,div_mul_cancel₀ _ (m.zone l).hp.ne',Track.L,Track.D,Track.C]
      ring
    rw [e]
    apply (abs_add_le ..).trans
    apply (add_le_add (abs_add_le ..) le_rfl).trans
    rw [abs_mul,abs_of_pos (m.zone l).hp]
    linarith only [m.centre l,m.curvature l,
      mul_le_mul_of_nonneg_right (m.angular_le l) (m.zone l).hp.le]
  apply (abs_add_le ..).trans
  have a := z.hnn s
  have h : z.h s*z.Y s≤τ*Radius.B^2 :=
    mul_le_mul l ((z.YB s).trans (by nlinarith only [Radius.B_large])) (z.Ynn s) m.pos.le
  linarith only [Pitch.product_bound z.t_le (z.A_le s),Pitch.product_bound z.a_le (z.E_le s),
    mul_le_mul_of_nonneg_left h a,mul_nonneg (mul_nonneg m.pos.le a) (sq_nonneg Radius.B)]
end Cutoff

end

/-! ## The squared transverse estimate on the scaled track -/

section
open Decay Decay.Track
variable {w α θ τ s t x : ℝ} {z : Track w α θ}

def driftCost := 10^7*Decay.N*114^2*Radius.B^4*cost

theorem driftCost_pos : 0<driftCost := by
  have := Decay.N_pos
  have := Radius.B_pos
  have := cost_pos
  unfold driftCost
  positivity

theorem track_bound (z : Track w α θ) (a : 1≤Decay.N*α) (s : ℝ) :
    θ*(θ*z.A s+α*z.E s)^2≤driftCost*w*z.h s^2 := by
  obtain ⟨τ,m,h⟩ := cutoff_exists z a
  have q := pow_le_pow_left₀ (abs_nonneg _) (m.impulse s) 2
  rw [sq_abs] at q
  have i : θ≤10^7*Decay.N*g α θ := by
    unfold g
    linarith only [mul_le_mul_of_nonneg_left a z.tp.le]
  apply (mul_le_mul i q (sq_nonneg _) (z.tp.le.trans i)).trans
  apply le_of_eq
  unfold driftCost
  linear_combination 10^7*Decay.N*114^2*Radius.B^4*z.h s^2*h

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.Cutoff.envelope
#print axioms ClosedSimilarity.Limits.Remainders.Cutoff.angular_le
#print axioms ClosedSimilarity.Limits.Remainders.Cutoff.impulse
#print axioms ClosedSimilarity.Limits.Remainders.track_bound
