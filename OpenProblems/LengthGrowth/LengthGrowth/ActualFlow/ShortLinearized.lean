import LengthGrowth.ActualFlow.ShortVolterra

/-! The pointwise first variation of the full quarter-arc equation and
its difference from the constant-coefficient operator at the circular end. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Quarter

def linearized (K v : ℝ → ℝ) (s : ℝ) : ℝ :=
  -deriv (deriv (deriv (deriv v))) s - 5/2 * (K s)^2 * deriv (deriv v) s
    + (G K s - 6 * K s * deriv K s) * deriv v s
    + (1/2 - 5 * K s * deriv (deriv K) s - 3 * (deriv K s)^2 - 5/2 * (K s)^4) * v s
    + variation K v s * deriv K s

/-- A pointwise directional derivative, without any assertion of invertibility
on function spaces. -/
theorem B_variation {K v : ℝ → ℝ} (hK : ContDiff ℝ 4 K) (hv : ContDiff ℝ 4 v)
    (h0 : v 0 = 0) (s : ℝ) :
    HasDerivAt (fun t => B (fun r => K r + t * v r) s) (linearized K v s) 0 := by
  have D {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (t : ℝ) :
      deriv (fun r => f r + t * g r) = fun r => deriv f r + t * deriv g r := by
    funext r
    exact (((hf.differentiable one_ne_zero) r).hasDerivAt.add
      (((hg.differentiable one_ne_zero) r).hasDerivAt.const_mul t)).deriv
  have k' : ContDiff ℝ 3 (deriv K) := hK.deriv'
  have v' : ContDiff ℝ 3 (deriv v) := hv.deriv'
  have k'' : ContDiff ℝ 2 (deriv (deriv K)) := k'.deriv'
  have v'' : ContDiff ℝ 2 (deriv (deriv v)) := v'.deriv'
  have k''' : ContDiff ℝ 1 (deriv (deriv (deriv K))) := k''.deriv'
  have v''' : ContDiff ℝ 1 (deriv (deriv (deriv v))) := v''.deriv'
  have dk := D (hK.of_le (by norm_num)) (hv.of_le (by norm_num))
  have dp := D (k'.of_le (by norm_num)) (v'.of_le (by norm_num))
  have dq := D (k''.of_le (by norm_num)) (v''.of_le (by norm_num))
  have dr := D k''' v'''
  have line (a b : ℝ) : HasDerivAt (fun t => a + t * b) b 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a
  have u := line (K s) (v s)
  have p := line (deriv K s) (deriv v s)
  have q := line (deriv (deriv K) s) (deriv (deriv v) s)
  have r := line (deriv (deriv (deriv (deriv K))) s) (deriv (deriv (deriv (deriv v))) s)
  have g := G_variation (hK.of_le (by norm_num)) (hv.of_le (by norm_num)) h0 s
  have f := r.neg.sub (((u.pow 2).const_mul (5/2)).mul q)
  have f' := (f.sub ((u.const_mul 3).mul (p.pow 2))).sub ((u.pow 5).const_mul (1/2))
  unfold B
  simp_rw [dk, dp, dq, dr]
  apply ((f'.add (u.const_mul (1/2))).add (g.mul p)).congr_deriv
  unfold linearized
  simp only [Pi.pow_apply, zero_mul, add_zero]
  ring

/-- The limiting operator includes the drift -w of the rotating front. -/
def farOperator (w : ℝ) (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  -deriv (deriv (deriv (deriv v))) s - 5/2 * deriv (deriv v) s
    - 2 * v s - w * deriv v s

/-- The difference contains at most two spatial derivatives of v. -/
theorem far_difference (K v : ℝ → ℝ) (w s : ℝ) :
    linearized K v s - farOperator w v s =
      5/2 * (1 - (K s)^2) * deriv (deriv v) s
      + (G K s + w - 7 * K s * deriv K s) * deriv v s
      + (5/2 * (1 - (K s)^4) - 5 * K s * deriv (deriv K) s - 2 * (deriv K s)^2) * v s
      - 2 * deriv K s * ∫ r in (0:ℝ)..s, (deriv (deriv K) r + (K r)^3) * v r := by
  unfold linearized farOperator variation
  ring

#print axioms B_variation
#print axioms far_difference

end LengthGrowth.RotatingFront.Quarter
