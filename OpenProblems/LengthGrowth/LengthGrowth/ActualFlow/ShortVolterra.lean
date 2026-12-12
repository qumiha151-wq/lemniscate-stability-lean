import LengthGrowth.ActualFlow.ShortStationary

/-! First variation of the normalized tangential velocity. For a fixed point
of evaluation all integrals have finite endpoints. A polynomial expansion in
the variation parameter suffices to differentiate under the integral. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Quarter

/-- The Volterra term in the linearized quarter-arc equation. -/
def variation (K v : ℝ → ℝ) (s : ℝ) : ℝ :=
  -K s * deriv v s + deriv K s * v s -
    2 * ∫ r in (0:ℝ)..s, (deriv (deriv K) r + (K r)^3) * v r

private theorem integral_line {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (s t : ℝ) :
    (∫ r in (0:ℝ)..s, f r + t * g r) =
      (∫ r in (0:ℝ)..s, f r) + t * ∫ r in (0:ℝ)..s, g r := by
  rw [intervalIntegral.integral_add (hf.intervalIntegrable 0 s)
    ((hg.const_mul t).intervalIntegrable 0 s), intervalIntegral.integral_const_mul]

private theorem quartic_integral {a b c d e : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hd : Continuous d) (he : Continuous e) (s : ℝ) :
    HasDerivAt (fun t => ∫ r in (0:ℝ)..s,
      a r + t * (b r + t * (c r + t * (d r + t * e r)))) (∫ r in (0:ℝ)..s, b r) 0 := by
  have h (t : ℝ) :
      (∫ r in (0:ℝ)..s, a r + t * (b r + t * (c r + t * (d r + t * e r)))) =
        (∫ r in (0:ℝ)..s, a r) + t * ((∫ r in (0:ℝ)..s, b r) +
        t * ((∫ r in (0:ℝ)..s, c r) + t * ((∫ r in (0:ℝ)..s, d r) +
        t * ∫ r in (0:ℝ)..s, e r))) := by
    have hd' : Continuous (fun r => d r + t * e r) := hd.add (he.const_mul t)
    have hc' : Continuous (fun r => c r + t * (d r + t * e r)) := hc.add (hd'.const_mul t)
    have hb' : Continuous (fun r => b r + t * (c r + t * (d r + t * e r))) := hb.add (hc'.const_mul t)
    rw [integral_line ha hb', integral_line hb hc', integral_line hc hd', integral_line hd he]
  simp_rw [h]
  have ht := hasDerivAt_id' (0:ℝ)
  have const (a : ℝ) := hasDerivAt_const (0:ℝ) a
  apply ((const _).add (ht.mul ((const _).add (ht.mul
    ((const _).add (ht.mul ((const _).add (ht.mul (const _))))))))).congr_deriv
  simp

private theorem bulk_deriv {K v : ℝ → ℝ} (ck : Continuous K) (cv : Continuous v)
    (ck' : Continuous (deriv K)) (cv' : Continuous (deriv v)) (s : ℝ) :
    HasDerivAt (fun t => ∫ r in (0:ℝ)..s,
      (deriv K r + t * deriv v r)^2 + (1 - (K r + t * v r)^4) / 2)
      (∫ r in (0:ℝ)..s, 2 * deriv K r * deriv v r - 2 * (K r)^3 * v r) 0 := by
  have hp := quartic_integral
    (a := fun r => (deriv K r)^2 + (1 - (K r)^4) / 2)
    (b := fun r => 2 * deriv K r * deriv v r - 2 * (K r)^3 * v r)
    (c := fun r => (deriv v r)^2 - 3 * (K r)^2 * (v r)^2)
    (d := fun r => -2 * K r * (v r)^3) (e := fun r => -(v r)^4 / 2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) s
  apply hp.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t => by
    dsimp only
    congr 1
    funext r
    ring

private theorem integrate_parts {K v : ℝ → ℝ} (ck : Continuous K)
    (hk : ContDiff ℝ 1 (deriv K)) (hv : ContDiff ℝ 1 v) (h0 : v 0 = 0) (s : ℝ) :
    (∫ r in (0:ℝ)..s, 2 * deriv K r * deriv v r - 2 * (K r)^3 * v r) =
      2 * (deriv K s * v s) - 2 * ∫ r in (0:ℝ)..s, (deriv (deriv K) r + (K r)^3) * v r := by
  obtain ⟨dk, ck''⟩ := contDiff_one_iff_deriv.mp hk
  obtain ⟨dv, cv'⟩ := contDiff_one_iff_deriv.mp hv
  have ck' := hk.continuous
  have cv := hv.continuous
  let D := fun r => 2 * (deriv (deriv K) r * v r + deriv K r * deriv v r)
  let g := fun r => (deriv (deriv K) r + (K r)^3) * v r
  have cD : Continuous D := by unfold D; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have hd (r : ℝ) : HasDerivAt (fun x => 2 * (deriv K x * v x)) (D r) r :=
    ((dk r).hasDerivAt.mul (dv r).hasDerivAt).const_mul 2
  have eq : (fun r => 2 * deriv K r * deriv v r - 2 * (K r)^3 * v r) =
      fun r => D r - 2 * g r := by
    funext r
    unfold D g
    ring
  rw [eq, intervalIntegral.integral_sub (cD.intervalIntegrable 0 s)
    ((cg.const_mul 2).intervalIntegrable 0 s),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (cD.intervalIntegrable 0 s),
    intervalIntegral.integral_const_mul]
  simp only [h0, mul_zero, sub_zero, g]

/-- Formula (6) is the derivative of the integral definition of G along v.
No decay at infinity is needed for this finite-interval identity. -/
theorem G_variation {K v : ℝ → ℝ} (hK : ContDiff ℝ 2 K) (hv : ContDiff ℝ 1 v)
    (h0 : v 0 = 0) (s : ℝ) :
    HasDerivAt (fun t => G (fun r => K r + t * v r) s) (variation K v s) 0 := by
  have hk : ContDiff ℝ 1 (deriv K) := hK.deriv'
  have dk := hK.differentiable (by norm_num)
  obtain ⟨dv, cv'⟩ := contDiff_one_iff_deriv.mp hv
  have hder (t : ℝ) :
      deriv (fun r => K r + t * v r) = fun r => deriv K r + t * deriv v r :=
    funext fun r => ((dk r).hasDerivAt.add ((dv r).hasDerivAt.const_mul t)).deriv
  have hp := bulk_deriv hK.continuous hv.continuous hk.continuous cv' s
  rw [integrate_parts hK.continuous hk hv h0] at hp
  have line (a b : ℝ) : HasDerivAt (fun t => a + t * b) b 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a
  unfold G
  simp_rw [hder]
  apply ((((line (K s) (v s)).neg).mul (line (deriv K s) (deriv v s))).add hp).congr_deriv
  unfold variation
  simp only [Pi.neg_apply]
  ring

#print axioms G_variation

end LengthGrowth.RotatingFront.Quarter
