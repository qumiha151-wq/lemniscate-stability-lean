import SolitonClassification.RotationReturnPhysical

noncomputable section
open Real MeasureTheory Set
namespace ClosedSimilarity.BernAdj.Reflection

/-- Even and odd parts under reflection about the midpoint of [l,r]. -/
def symmPart (l r : ℝ) (f : ℝ → ℝ) (s : ℝ) := (f s + f (l+r-s))/2
def antiPart (l r : ℝ) (f : ℝ → ℝ) (s : ℝ) := (f s - f (l+r-s))/2

private theorem half_angle_sq (x y : ℝ) :
    ((cos x - cos y)/2)^2 + ((sin x + sin y)/2)^2 ≤ ((x+y)/2)^2 := by
  have cs := Real.cos_two_mul' ((x+y)/2)
  rw [show 2 * ((x+y)/2) = x+y by ring,cos_add] at cs
  have b := pow_le_pow_left₀ (abs_nonneg _) (show |sin ((x+y)/2)| ≤ |(x+y)/2| from Real.abs_sin_le_abs) 2
  rw [sq_abs,sq_abs] at b
  linarith only [b,cs,sin_sq_add_cos_sq x,sin_sq_add_cos_sq y,sin_sq_add_cos_sq ((x+y)/2)]

private theorem sum_sq_integral {f g h : ℝ → ℝ} {l s : ℝ}
    (cf : Continuous f) (cg : Continuous g) (ch : Continuous h) (ls : l ≤ s)
    (cap : ∀ t, f t^2 + g t^2 ≤ h t^2) :
    (∫ t in l..s,f t)^2 + (∫ t in l..s,g t)^2 ≤ (s-l)*(∫ t in l..s,h t^2) := by
  have cs (u : ℝ → ℝ) (cu : Continuous u) :
      (∫ t in l..s,u t)^2 ≤ (s-l)*(∫ t in l..s,u t^2) := by
    simpa using LowBending.interval_integral_mul_sq_le
      (f:=fun _ : ℝ => (1:ℝ)) continuous_const cu ls
  have hfg := intervalIntegral.integral_mono_on (μ:=volume) ls
    (((cf.pow 2).add (cg.pow 2)).intervalIntegrable ..) ((ch.pow 2).intervalIntegrable ..)
    (fun t _ => cap t)
  simp only [Pi.add_apply,Pi.pow_apply] at hfg
  have i : IntervalIntegrable (fun t => f t ^ 2) volume l s := (cf.pow 2).intervalIntegrable ..
  have j : IntervalIntegrable (fun t => g t ^ 2) volume l s := (cg.pow 2).intervalIntegrable ..
  rw [intervalIntegral.integral_add i j] at hfg
  linarith only [cs f cf,cs g cg,mul_le_mul_of_nonneg_left hfg (sub_nonneg.mpr ls)]

variable {a b L l r : ℝ} (z : PeriodicSupportProfile a b L) {θ : ℝ → ℝ}

private theorem from_marker (dθ : ∀ s, HasDerivAt θ (z.k s) s)
    (pl : z.p l = 0) (ql : z.q l = 0) (s : ℝ) :
    (∫ t in l..s,cos (θ s-θ t)) = z.q s ∧
    (∫ t in l..s,sin (θ s-θ t)) = -z.p s := by
  have cθ : Continuous θ := continuous_iff_continuousAt.mpr fun t => (dθ t).continuousAt
  let φ := fun t => θ s-θ t
  have cp : Continuous φ := continuous_const.sub cθ
  have cpc : Continuous (fun t => cos (φ t)) := Real.continuous_cos.comp cp
  have cps : Continuous (fun t => sin (φ t)) := Real.continuous_sin.comp cp
  have dp (t : ℝ) : HasDerivAt φ (-z.k t) t := (dθ t).const_sub _
  have dq (t : ℝ) : HasDerivAt (fun u => z.q u*cos (φ u)+z.p u*sin (φ u)) (cos (φ t)) t := by
    apply (((z.dq t).mul (dp t).cos).add ((z.dp t).mul (dp t).sin)).congr_deriv
    ring
  have dh (t : ℝ) : HasDerivAt (fun u => z.q u*sin (φ u)-z.p u*cos (φ u)) (sin (φ t)) t := by
    apply (((z.dq t).mul (dp t).sin).sub ((z.dp t).mul (dp t).cos)).congr_deriv
    ring
  constructor
  · simpa [φ,pl,ql] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t (_ : t ∈ uIcc l s) => dq t) (cpc.intervalIntegrable ..)
  · simpa [φ,pl,ql] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t (_ : t ∈ uIcc l s) => dh t) (cps.intervalIntegrable ..)

/-- The two support differences are controlled by the variation of
the even part of the angle on the initial segment. -/
theorem pointwise (dθ : ∀ s, HasDerivAt θ (z.k s) s)
    (pl : z.p l = 0) (ql : z.q l = 0) (pr : z.p r = 0) (qr : z.q r = 0)
    {s : ℝ} (ls : l ≤ s) :
    symmPart l r z.q s ^2 + antiPart l r z.p s ^2 ≤
      (s-l) * (∫ t in l..s,(symmPart l r θ s - symmPart l r θ t)^2) := by
  let J := fun t : ℝ => l+r-t
  let A := fun t => θ s-θ t
  let B := fun t => θ (J s)-θ (J t)
  let f := fun t => (cos (A t)-cos (B t))/2
  let g := fun t => (sin (A t)+sin (B t))/2
  have cθ : Continuous θ := continuous_iff_continuousAt.mpr fun t => (dθ t).continuousAt
  have cJ : Continuous J := continuous_const.sub continuous_id
  have cA : Continuous A := continuous_const.sub cθ
  have cB : Continuous B := continuous_const.sub (cθ.comp cJ)
  have cAc : Continuous (fun t => cos (A t)) := Real.continuous_cos.comp cA
  have cAs : Continuous (fun t => sin (A t)) := Real.continuous_sin.comp cA
  have cBc : Continuous (fun t => cos (B t)) := Real.continuous_cos.comp cB
  have cBs : Continuous (fun t => sin (B t)) := Real.continuous_sin.comp cB
  have cf : Continuous f := (cAc.sub cBc).div_const _
  have cg : Continuous g := (cAs.add cBs).div_const _
  have ch : Continuous (fun t => symmPart l r θ s - symmPart l r θ t) :=
    continuous_const.sub ((cθ.add (cθ.comp cJ)).div_const _)
  have left := from_marker z dθ pl ql s
  change (∫ t in l..s,cos (A t)) = z.q s ∧ (∫ t in l..s,sin (A t)) = -z.p s at left
  have right := from_marker z dθ pr qr (J s)
  have rev (u : ℝ → ℝ) : (∫ t in l..s,u (B t)) = -(∫ t in r..J s,u (θ (J s)-θ t)) := by
    rw [intervalIntegral.integral_comp_sub_left (f:=fun t => u (θ (J s)-θ t)),
      show l+r-l = r by ring,intervalIntegral.integral_symm]
  have F : (∫ t in l..s,f t) = symmPart l r z.q s := by
    dsimp only [f]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
      (cAc.intervalIntegrable ..) (cBc.intervalIntegrable ..),rev cos,left.1,right.1]
    simp [symmPart,J]
  have G : (∫ t in l..s,g t) = -antiPart l r z.p s := by
    dsimp only [g]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add
      (cAs.intervalIntegrable ..) (cBs.intervalIntegrable ..),rev sin,left.2,right.2]
    dsimp only [antiPart,J];ring
  rw [←F,←neg_sq (antiPart l r z.p s),←G]
  apply sum_sq_integral cf cg ch ls
  intro t
  rw [show symmPart l r θ s - symmPart l r θ t = (A t + B t)/2 by
    dsimp only [symmPart,A,B,J];ring]
  exact half_angle_sq _ _

end ClosedSimilarity.BernAdj.Reflection
#print axioms ClosedSimilarity.BernAdj.Reflection.pointwise
