import SolitonClassification.Minimum.Physical

/-! # All winding numbers under the bending bound -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Turning
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Minimum

open Physical

theorem total_turn (C : ClosedUnitFrenetCurve) :
    ∃ n : ℤ, (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=n*tau := by
  rw [C.positionCurvature_eq]
  exact C.lowBendingCurve.curvature_turns_integer

theorem wind_bound (C : ClosedUnitFrenetCurve) :
    (∫ s in (0:ℝ)..C.period,C.positionCurvature s)^2 ≤ C.period*bending C := by
  rw [bending,C.positionCurvature_eq]
  have p := LowBending.interval_integral_mul_sq_le (continuous_const (y:=(1:ℝ)))
    C.lowBendingCurve.curvature_continuous C.period_pos.le
  change (∫ s in (0:ℝ)..C.period,1*C.k s)^2 ≤ (∫ _ in (0:ℝ)..C.period,(1:ℝ)^2)*
    (∫ s in (0:ℝ)..C.period,C.k s^2) at p
  simpa using p

theorem alternative (C : ClosedUnitFrenetCurve) (cap : C.period*bending C ≤ 4*π^2+74) :
    (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0 ∨
    ∃ n : ℤ, (n=1 ∨ n= -1) ∧
      (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=n*tau := by
  obtain ⟨n,h⟩ := total_turn C
  have j := (wind_bound C).trans cap
  rw [h,mul_pow] at j
  have u : (n:ℝ)^2 < 4 := by
    by_contra! hn
    have q := mul_le_mul_of_nonneg_right hn (sq_nonneg tau)
    have i : tau^2=4*π^2 := by unfold tau;ring
    linarith only [q,j,i,base_lower]
  have i : -2 < (n:ℝ) ∧ (n:ℝ)<2 := by constructor <;> nlinarith
  have m : -2<n ∧ n<2 := by exact_mod_cast i
  rcases show n=0 ∨ n=1 ∨ n= -1 by omega with l|l
  · left;simpa only [l,Int.cast_zero,zero_mul] using h
  · exact Or.inr ⟨n,l,h⟩

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

open Physical

/-- Constant signed curvature and explicit coordinates with one winding. -/
def Round (C : ClosedUnitFrenetCurve) : Prop :=
  ∃ (K : ℝ) (O A : ℂ), (K*C.period=tau ∨ K*C.period= -tau) ∧
    (∀ s,C.k s=K) ∧ A≠0 ∧ ∀ s,(C.x s:ℂ)+(C.y s:ℂ)*Complex.I=
      O+A*Complex.exp (((K*s:ℝ):ℂ)*Complex.I)

theorem Round.energy {C : ClosedUnitFrenetCurve} (h : Round C) :
    C.period*bending C=4*π^2 := by
  obtain ⟨K,_,_,w,k,_⟩ := h
  have r : (K*C.period)^2=tau^2 := by rcases w with i|i <;> simp [i]
  rw [bending,C.positionCurvature_eq]
  simp only [k,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  rw [tau] at r;linarith only [r]

theorem sublevel (C : ClosedUnitFrenetCurve) (cap : C.period*bending C ≤ 4*π^2+74)
    (w : loss C ≤ 0) :
    (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0 ∨ Round C := by
  rcases alternative C cap with m|⟨n,h,r⟩
  · exact Or.inl m
  right
  let K := (n:ℝ)*tau/C.period
  have l : K*C.period=tau ∨ K*C.period= -tau := by
    unfold K;rw [div_mul_cancel₀ _ C.period_pos.ne']
    rcases h with rfl|rfl <;> norm_num
  have kn : K≠0 := by
    intro e
    rcases l with i|i <;> rw [e,zero_mul] at i <;> linarith only [i,tp]
  have k := one_turn C h r cap w
  obtain ⟨O,A,y,a⟩ := C.low_bending_circle_parametrization K kn k
  exact ⟨K,O,A,l,k,y,a⟩

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

open Physical Paired Endpoint

theorem price : 36*π ≤ 4*π^2+74 := by nlinarith [pi_gt_d4,pi_lt_d4]

/-- No winding or sign hypothesis, even with a rotational term. -/
theorem alternatives (C : ClosedUnitFrenetCurve) {α b u v : ℝ}
    (shape : Similarity C α b u v) (cap : C.period*bending C ≤ 36*π) :
    Round C ∨ (b=0 ∧ 0 < α ∧ Once C α (-u/α) (-v/α)) := by
  rcases sublevel C (cap.trans price) (identity shape).le with h|h
  · exact Or.inr (zero_turn C shape h cap)
  · exact Or.inl h

end ClosedSimilarity.Minimum

#print axioms ClosedSimilarity.Minimum.total_turn
#print axioms ClosedSimilarity.Minimum.wind_bound
#print axioms ClosedSimilarity.Minimum.alternative
#print axioms ClosedSimilarity.Minimum.Round.energy
#print axioms ClosedSimilarity.Minimum.sublevel
#print axioms ClosedSimilarity.Minimum.alternatives
