import SolitonClassification.Remainders.InnerContact

/-! # Radius and transverse stress for arbitrary periodic supports -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Pitch Radius Exponential
variable {a b s t x y w H C h c δ M : ℝ} {z : Pitch.Orbit a b} {p : Circuit}

def stepSize (A : ℝ) := A^(-(2 / 3 : ℝ))

theorem step_top : Tendsto stepSize atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/3)

theorem step_cube (p : Circuit) : stepSize p.A^3=1/p.H := by
  rw [stepSize,←Real.rpow_mul_natCast p.Ap.le,show -(2/3:ℝ)*↑(3:ℕ)= -↑(2:ℕ) by norm_num,
    Real.rpow_neg p.Ap.le,Real.rpow_natCast,p.A_sq,one_div]

theorem step_original (p : Circuit) : stepSize p.A^2*p.A=p.A^(-(1:ℝ)/3) := by
  rw [stepSize,←Real.rpow_mul_natCast p.Ap.le,←Real.rpow_add_one p.Ap.ne',
    show -(2/3:ℝ)*↑(2:ℕ)+1= -(1:ℝ)/3 by norm_num]

theorem conditions (C : ℝ) : ∀ᶠ A in atTop,
    stepSize A≤1 ∧ gate C (stepSize A)≤1/4 ∧ axisError C*stepSize A^2≤1/2 ∧
    2*contactScale^2*innerCap C*stepSize A^2≤constants.d := by
  have e (B : ℝ) : Tendsto (fun A => B*stepSize A^2) atTop (𝓝 0) := by
    simpa using (step_top.pow 2).const_mul B
  have v : Tendsto (fun A => gate C (stepSize A)) atTop (𝓝 0) := by
    simpa only [gate,mul_zero] using step_top.const_mul (1000000*C)
  exact (step_top.eventually (ge_mem_nhds zero_lt_one)).and
    ((v.eventually (ge_mem_nhds (by norm_num))).and
      (((e _).eventually (ge_mem_nhds (by norm_num))).and
        ((e _).eventually (ge_mem_nhds constants.dp))))

theorem real_radius (p : Circuit) (u : p.a^2+p.b^2=1) (x : ℝ) :
    ‖p.slow.Y (x/p.A)‖*p.A=√(p.z.R x) := by
  have := p.Ap
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [mul_pow,circuit_radius p u,mul_div_cancel₀ _ p.Ap.ne',p.A_sq,div_mul_cancel₀ _ p.Hp.ne',
    Real.sq_sqrt (by unfold Orbit.R;positivity)]

theorem physical_radius : ∃ K : ℝ, 0<K ∧ ∃ A₀ : ℝ, ∀ p : Circuit, p.a^2+p.b^2=1 →
    A₀≤p.A → ∀ x, Farthest p x → |√(p.z.R x)-D*p.A|≤K*p.A^(-(1:ℝ)/3) := by
  obtain ⟨C,g,b⟩ := ((eventually_ge_atTop 1).and common).exists
  obtain ⟨A₀,k⟩ := eventually_atTop.1 (conditions C)
  have v : 0<radiusCost C := by
    have := D_pos
    have := reach_pos C
    unfold radiusCost axisError
    positivity
  refine ⟨_,v,A₀,?_⟩
  intro p u a x f
  obtain ⟨i,j,m,n⟩ := k _ a
  have q : Large p (stepSize p.A) C :=
    ⟨u,Real.rpow_pos_of_pos p.Ap _,step_cube p,i,g,b,j⟩
  have e := mul_le_mul_of_nonneg_right (local_radius f q m n) p.Ap.le
  rw [←real_radius p u,←sub_mul,abs_mul,abs_of_pos p.Ap,←step_original]
  exact e.trans_eq (mul_assoc ..)

end

/-! ## Uniform radius and transverse stress on periodic supports -/

section
open Pitch Radius Exponential
variable {a b s t x y w H C h c δ M : ℝ} {z : Pitch.Orbit a b} {p : Circuit}

/-- R is the squared length of the force in the Frenet frame. With unit
generator it is the squared geometric radius. The quotient is zero at
a stress zero. Neither position nor tangent has to close after one orbit. -/
theorem uniform_radius :
    ∃ K : ℝ, 0<K ∧ ∃ A₀ : ℝ, ∀ p : Circuit, p.a^2+p.b^2=1 → A₀≤p.A →
      (∀ x, Farthest p x → |√(p.z.R x)-D*p.A|≤K*p.A^(-(1:ℝ)/3)) ∧
      ∀ s, |p.b| *transverse p.z s^2/size p.z s≤K*p.A^2 := by
  obtain ⟨B,b,A,h⟩ := physical_radius
  let K := max B transverseCost
  have i : 0<K := b.trans_le (le_max_left ..)
  refine ⟨K,i,A,?_⟩
  intro p u a
  constructor
  · intro x f
    exact (h p u a x f).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_pos_of_pos p.Ap _).le)
  intro s
  rw [p.A_sq]
  have j := p.Hp
  rcases (size_nn p.z s).eq_or_lt with r|r
  · rw [←r,div_zero]
    positivity
  rw [div_le_iff₀ r]
  exact (circuit_transverse p u s).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) j.le) r.le)

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.step_original
#print axioms ClosedSimilarity.Limits.Remainders.physical_radius
#print axioms ClosedSimilarity.Limits.Remainders.uniform_radius
