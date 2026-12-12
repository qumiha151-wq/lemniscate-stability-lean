import LengthGrowth.ActualFlow.ScaleStretch
import LengthGrowth.ActualFlow.ArcTruncate

/-! Affine pullback of the curvature relative to the truncated physical
profile. The chart velocity multiplies only the perturbation derivative. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 850000

def pulled (a : Profile) (L b : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  let s := stretch (L t) (b t) * x
  k t s - truncated a (L t + b t) s

/-- Time differentiation at fixed physical s when the physical length
has velocity -G. Only positivity of that length is needed. -/
theorem truncated_time (a : Profile) {l : ℝ → ℝ} {t G : ℝ}
    (hl : 0 < l t) (he : HasDerivAt l (-G) t) (s : ℝ) :
    HasDerivAt (fun r => truncated a (l r) s)
      (-(G * rate (l t) 1 (4*s) * (a.k s - 1))) t := by
  have hq := (hasDerivAt_const t (4*s)).div he hl.ne'
  have hχ := (χ_smooth.differentiable (by simp) (4*s / l t)).hasDerivAt
  apply (((hχ.comp t hq).mul_const (a.k s - 1)).const_add 1).congr_deriv
  unfold rate
  ring

private theorem truncated_joint (a : Profile) {l : ℝ → ℝ} {t : ℝ}
    (hl : 0 < l t) (he : DifferentiableAt ℝ l t) (s : ℝ) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ => truncated a (l z.1) z.2) (t,s) := by
  have hχ : Differentiable ℝ χ := χ_smooth.differentiable (by simp)
  have hk : Differentiable ℝ a.k := fun x => (a.dk x).differentiableAt
  unfold truncated core cutoff
  fun_prop (disch := exact hl.ne')

/-- General two-variable chain rule in the affine coordinate.
The spatial derivative on the right is with respect to x. -/
theorem pull_chain {f : ℝ → ℝ → ℝ} {m : ℝ → ℝ} {t x : ℝ}
    (hm : DifferentiableAt ℝ m t) (hp : m t ≠ 0)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, m t*x)) :
    HasDerivAt (fun r => f r (m r*x))
      (deriv (fun r => f r (m t*x)) t +
        deriv m t / m t * x * deriv (fun y => f t (m t*y)) x) t := by
  let D := fderiv ℝ (Function.uncurry f) (t,m t*x)
  have hd : HasFDerivAt (Function.uncurry f) D (t,m t*x) := hf.hasFDerivAt
  have ht : HasDerivAt (fun r => f r (m t*x)) (D (1,0)) t := by
    have hh := hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (m t*x)))
    exact hh
  have hs : HasDerivAt (fun y => f t (m t*y)) (D (0,m t)) x := by
    have e : HasDerivAt (fun y => m t*y) (m t) x := by
      simpa using (hasDerivAt_id' x).const_mul (m t)
    exact hd.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk e)
  have he : D (1,deriv m t*x) = D (1,0) + deriv m t / m t * x * D (0,m t) := by
    have h : ((1,deriv m t*x) : ℝ × ℝ) =
        (1,0) + (deriv m t / m t * x) • ((0,m t) : ℝ × ℝ) := by
      ext
      · simp
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, zero_add]
        field_simp
    rw [h, map_add, map_smul, smul_eq_mul]
  rw [ht.deriv, hs.deriv, ← he]
  exact hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hm.hasDerivAt.mul_const x))

variable (a : Profile) {L b : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {t ω G : ℝ}

theorem pulled_time (hL : 1 ≤ L t) (hb : |b t| ≤ 1/2)
    (hl : HasDerivAt L ω t) (he : HasDerivAt (fun r => L r + b r) (-G) t)
    (x : ℝ) (hk : DifferentiableAt ℝ (Function.uncurry k) (t, stretch (L t) (b t) * x)) :
    let s := stretch (L t) (b t) * x
    HasDerivAt (fun r => pulled a L b k r x)
      (deriv (fun r => k r s) t + G * rate (L t + b t) 1 (4*s) * (a.k s - 1) +
        endRate (L t) (b t) ω G x * deriv (pulled a L b k t) x) t := by
  let l (r : ℝ) := L r + b r
  let m (r : ℝ) := stretch (L r) (b r)
  let s := m t * x
  let f (r y : ℝ) := k r y - truncated a (l r) y
  have hp : 0 < l t := by unfold l; linarith [(abs_le.mp hb).1]
  have db : HasDerivAt b (-G-ω) t := by
    rw [show b = (fun r => L r + b r) - L by funext r; simp]
    exact he.sub hl
  have hm : DifferentiableAt ℝ m t := (stretch_deriv hl db hL).differentiableAt
  have hf : DifferentiableAt ℝ (Function.uncurry f) (t,m t*x) :=
    hk.sub (truncated_joint a hp he.differentiableAt s)
  have dk : DifferentiableAt ℝ (fun r => k r s) t := by
    have hh := hk.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s))
    exact hh.differentiableAt
  have hdt : deriv (fun r => f r s) t =
      deriv (fun r => k r s) t + G * rate (l t) 1 (4*s) * (a.k s - 1) := by
    have e := (dk.hasDerivAt.sub (truncated_time a hp he s)).deriv
    rw [sub_neg_eq_add] at e
    exact e
  have h := pull_chain hm (stretch_pos hL hb).ne' hf
  rw [hdt, endRate_eq hl he hL x] at h
  exact h

theorem pulled_deriv (hL : 1 ≤ L t) (hb : |b t| ≤ 1/2)
    (hl : HasDerivAt L ω t) (he : HasDerivAt (fun r => L r + b r) (-G) t)
    (x : ℝ) (hk : DifferentiableAt ℝ (Function.uncurry k) (t, stretch (L t) (b t) * x)) :
    let s := stretch (L t) (b t) * x
    deriv (fun r => pulled a L b k r x) t =
      deriv (fun r => k r s) t + G * rate (L t + b t) 1 (4*s) * (a.k s - 1) +
        endRate (L t) (b t) ω G x * deriv (pulled a L b k t) x :=
  (pulled_time a hL hb hl he x hk).deriv

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.truncated_time
#print axioms LengthGrowth.RotatingFront.Rows.Join.pull_chain
#print axioms LengthGrowth.RotatingFront.Rows.Join.pulled_time
#print axioms LengthGrowth.RotatingFront.Rows.Join.pulled_deriv

