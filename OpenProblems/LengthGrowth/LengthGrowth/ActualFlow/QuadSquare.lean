import LengthGrowth.ActualFlow.QuadPoint

/-! Spatial L² estimate for the remainder of the curvature equation. The
highest derivatives in the right-hand side are controlled in L² only. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

theorem bNonlin_cont {K u : ℝ → ℝ} (hK : ContDiff ℝ 2 K) (hu : ContDiff ℝ 2 u) :
    Continuous (bNonlin K u) := by
  have hk := hK.continuous
  have hc := hu.continuous
  have dk : ContDiff ℝ 1 (deriv K) := hK.deriv'
  have du : ContDiff ℝ 1 (deriv u) := hu.deriv'
  have cp := dk.continuous
  have cq := (contDiff_one_iff_deriv.mp dk).2
  have cv := du.continuous
  have cz := (contDiff_one_iff_deriv.mp du).2
  have hv : Continuous (Quarter.variation K u) :=
    ((hk.neg.mul cv).add (cp.mul hc)).sub ((intervalIntegral.continuous_primitive
      (((cq.add (hk.pow 3)).mul hc).intervalIntegrable) 0).const_mul 2)
  have hi : Continuous (fun x => (deriv u x)^2 - 3 * (K x)^2 * (u x)^2 -
      2 * K x * (u x)^3 - (u x)^4 / 2) := by fun_prop
  have hg : Continuous (gNonlin K u) :=
    (hc.neg.mul cv).add (intervalIntegral.continuous_primitive hi.intervalIntegrable 0)
  have hl : Continuous (fun s => localQuadratic (K s) (deriv K s) (deriv (deriv K) s)
      (u s) (deriv u s) (deriv (deriv u) s)) := by
    unfold localQuadratic
    fun_prop
  exact (hl.add (hv.mul cv)).add (hg.mul (cp.add cv))

private theorem three_sq (a b c : ℝ) :
    (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
  linarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]

private theorem integrate_three {A B L δ ε : ℝ} {f g h : ℝ → ℝ}
    (hl : 0 ≤ L) (cf : Continuous f) (cg : Continuous g) (ch : Continuous h)
    (hf : ∀ s ∈ Icc (0:ℝ) L, |f s| ≤ A * (B + δ*|g s| + ε*|h s|)) :
    (∫ s in (0:ℝ)..L, (f s)^2) ≤ 3*A^2 * (L*B^2 +
      δ^2*(∫ s in (0:ℝ)..L, (g s)^2) + ε^2*(∫ s in (0:ℝ)..L, (h s)^2)) := by
  have ii : IntervalIntegrable (fun _ => B^2) volume 0 L := intervalIntegrable_const
  have ig := ((cg.pow 2).intervalIntegrable (μ := volume) 0 L).const_mul (δ^2)
  have ih := ((ch.pow 2).intervalIntegrable (μ := volume) 0 L).const_mul (ε^2)
  refine (intervalIntegral.integral_mono_on hl ((cf.pow 2).intervalIntegrable 0 L)
    (((ii.add ig).add ih).const_mul (3*A^2)) ?_).trans_eq ?_
  · intro s hs
    change (f s)^2 ≤ 3*A^2 * (B^2 + δ^2*(g s)^2 + ε^2*(h s)^2)
    rw [← sq_abs (f s)]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hf s hs) 2).trans ?_
    rw [mul_pow, mul_comm 3 (A^2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simpa only [mul_pow, sq_abs] using three_sq B (δ*|g s|) (ε*|h s|)
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (ii.add ig) ih,
      intervalIntegral.integral_add ii ig, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    simp only [Pi.pow_apply]

theorem quad_square {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L δ ε : ℝ} {K u w : ℝ → ℝ},
      0 ≤ L → 0 ≤ δ → 0 ≤ ε → δ ≤ 1 →
      ContDiff ℝ 2 K → ContDiff ℝ 2 u → ContDiff ℝ 2 w →
      (∀ x ∈ Icc (0:ℝ) L, |K x| ≤ D ∧ |deriv K x| ≤ D ∧ |deriv (deriv K) x| ≤ D) →
      (∀ x ∈ Icc (0:ℝ) L, |u x| ≤ δ ∧ |deriv u x| ≤ δ ∧ |w x| ≤ δ ∧ |deriv w x| ≤ δ) →
      (∀ x ∈ Icc (0:ℝ) L, |u x - w x| ≤ ε ∧ |deriv u x - deriv w x| ≤ ε) →
      (∫ s in (0:ℝ)..L, (bNonlin K u s - bNonlin K w s)^2) ≤
        C * (L*((1+L)*δ*ε)^2 +
          δ^2*(∫ s in (0:ℝ)..L, (deriv (deriv u) s - deriv (deriv w) s)^2) +
          ε^2*(∫ s in (0:ℝ)..L, (deriv (deriv w) s)^2)) := by
  obtain ⟨A,hA,ha⟩ := quad_point hD
  refine ⟨3*A^2, by positivity, ?_⟩
  intro L δ ε K u w hL hδ he h₁ hK hu hw h H hd
  have cu := (contDiff_one_iff_deriv.mp (show ContDiff ℝ 1 (deriv u) from hu.deriv')).2
  have cw := (contDiff_one_iff_deriv.mp (show ContDiff ℝ 1 (deriv w) from hw.deriv')).2
  refine integrate_three hL ((bNonlin_cont hK hu).sub (bNonlin_cont hK hw)) (cu.sub cw) cw ?_
  intro s hs
  have sub : Icc (0:ℝ) s ⊆ Icc 0 L := Icc_subset_Icc_right hs.2
  refine (ha hs.1 hδ he h₁ hK hu hw (fun x hx => h x (sub hx))
    (fun x hx => H x (sub hx)) (fun x hx => hd x (sub hx))).trans ?_
  gcongr
  exact hs.2

#print axioms bNonlin_cont
#print axioms quad_square

end LengthGrowth.RotatingFront.Rows.Join
