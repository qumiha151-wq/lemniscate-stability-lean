import SolitonClassification.Remainders.PeakComparison

/-! # Two directions of the radius comparison above the cutoff -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
variable {n : ℕ}

def axisError (C : ℝ) := 4000000000000*C^3

theorem lower_fitted (h : Fitted d δ C (gate C δ) (π/2)) (k : gate C δ≤1/4)
    (v : d.r (π/2)=1) (b : pairing (d.U (π/2)) (-d.V (π/2))≤0) :
    1≤‖d.U (gate C δ)‖^2+axisError C*δ^2 := by
  have i := left_mem_Icc.mpr h.span.le
  have j := right_mem_Icc.mpr h.span.le
  have r := h.pos
  have a := h.cp
  rw [←second_end,←first_end] at b
  have p := peak_pair h k v b
  have q := (abs_le.mp (compare_pair h i j)).1
  have c : C≤C^2 := by nlinarith only [h.large]
  have s : -1300000*C^2*δ≤pairing (d.second (gate C δ)) (d.first (gate C δ)) := by
    linarith only [p,q,mul_le_mul_of_nonneg_right c r.le]
  have t := h.transport j i
  rw [first_end,norm_neg,d.V_norm,v,one_pow] at t
  have u := position_lower d (h.range i) (by positivity)
    (show 0≤1300000*C^2*δ by positivity) t (by linarith only [s])
  unfold axisError gate at *
  have w := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.large (by decide : 2≤(3:ℕ))) (sq_nonneg δ)
  linarith only [u,w,show 0≤C^3*δ^2 by positivity]

end

/-! ## Endpoint radius comparisons for the actual support -/

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
theorem peak_at (p : Circuit) : radius p.slow.W (p.o/p.A)=1 := by
  have q := p.scaled_size (p.o/p.A)
  rw [mul_div_cancel₀ _ p.Ap.ne'] at q
  change p.slow.w (p.o/p.A)=p.H/p.H at q
  rw [div_self p.Hp.ne'] at q
  rw [radius,show ‖p.slow.W (p.o/p.A)‖=1 from q,Real.sqrt_one]

theorem choose_axis (Z W : ℂ) : ∃ e : ℝ, e^2=1 ∧ pairing W ((e:ℂ)*Z)≤0 := by
  rcases le_total (pairing W Z) 0 with h|h
  · exact ⟨1,p₁,by rw [pair_real,one_mul];exact h⟩
  exact ⟨-1,m₁,by rw [pair_real,neg_one_mul];exact neg_nonpos.mpr h⟩

structure Large (p : Circuit) (δ C : ℝ) : Prop where
  unit : p.a^2+p.b^2=1
  pos : 0<δ
  cube : δ^3=1/p.H
  small : δ≤1
  large : 1≤C
  budget : Common C
  room : gate C δ≤1/4

namespace Large
variable (h : Large p δ C)
include h

theorem lower : ∃ t, 1≤‖position p t‖^2+axisError C*δ^2 := by
  let s := p.o/p.A
  obtain ⟨e,i,b⟩ := choose_axis (position p s) (-vectorStress p s)
  obtain ⟨d,m⟩ := place p s (π/2) i h.pos h.small
  have k := h.budget p h.unit m h.cube
  have a : d.r (π/2)=1 := (m.start_radius).trans (peak_at p)
  have u : pairing (d.U (π/2)) (-d.V (π/2))≤0 := by
    rw [m.start_U,m.start_V,pair_comm]
    exact b
  have q := lower_fitted (falling_arc k h.room a u) h.room a u
  rw [m.size] at q
  exact ⟨_,q⟩

theorem upper (s : ℝ) (r : gate C δ≤radius p.slow.W s) :
    ‖position p s‖^2≤1+axisError C*δ^2 := by
  have a := h.pos
  have q := h.large
  rcases le_total ‖position p s‖ 1 with i|i
  · exact (pow_le_one₀ (norm_nonneg _) i).trans (le_add_of_nonneg_right
      (by unfold axisError;positivity))
  obtain ⟨e,j,b⟩ := choose_axis (position p s) (vectorStress p s)
  obtain ⟨d,m⟩ := place p s 0 j h.pos h.small
  have k := h.budget p h.unit m h.cube
  have u := upper_fitted (rising_arc k h.room (by rwa [m.start_size])
    (by rwa [m.start_radius]) (by rw [m.start_U,m.start_V];exact b))
  rw [m.start_size] at u
  apply u.trans
  unfold axisError
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul
    (by norm_num : (400000:ℝ)≤4000000000000) (pow_le_pow_right₀ q (by decide : 2≤(3:ℕ)))
    (sq_nonneg _) (by norm_num)) (sq_nonneg δ))
end Large

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.lower_fitted
#print axioms ClosedSimilarity.Limits.Remainders.Large.lower
#print axioms ClosedSimilarity.Limits.Remainders.Large.upper
