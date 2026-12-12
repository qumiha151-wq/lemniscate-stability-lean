import SolitonClassification.BernoulliArcCenter
import SolitonClassification.CenteredBernoulliMarker

noncomputable section
open Set Real
namespace ClosedSimilarity.PeriodicSupportProfile

private theorem signs_of_cubic_cap {a b L : ℝ} (z : PeriodicSupportProfile a b L)
    (ha : 0 < a) (hL : 0 < L)
    (cap : ∀ s, z.k s * z.force s ≤ 5 / 18 * z.k s ^ 4) :
    ∃ n p, z.k n < 0 ∧ 0 < z.k p := by
  have nc : ¬ ∃ c, ∀ s, z.k s = c := by
    rintro ⟨c,hc⟩
    have signed : (∀ s, 0 ≤ z.k s) ∨ (∀ s, z.k s ≤ 0) := by
      rcases le_total 0 c with h|h
      · exact Or.inl fun s => by rw [hc]; exact h
      exact Or.inr fun s => by rw [hc]; exact h
    obtain ⟨K,nz,eq,k,_,p,q⟩ := z.one_sign_centered_circle ha hL signed
    have bad := cap 0
    rw [force,k,p,q] at bad
    have id : K * (-a * (-1 / K) - b * 0) = a := by field_simp; ring
    rw [id,eq] at bad
    linarith
  obtain ⟨⟨n,hn⟩,⟨p,hp⟩⟩ := z.both_curvature_excursions ha hL nc
  have rms := z.curvatureRMS_pos ha hL
  exact ⟨n,p,by linarith,by linarith⟩

theorem calibrated_cubic_slope {a L : ℝ} (z : PeriodicSupportProfile a 0 L)
    (ha : 0 < a) (hL : 0 < L)
    (cap : ∀ s, z.k s * z.force s ≤ 5 / 18 * z.k s ^ 4) :
    ∃ l, z.k l = 0 ∧ z.p l = 0 ∧ z.q l = 0 ∧ z.v l ^ 2 = 6 * a / 5 := by
  obtain ⟨_,_,hn,hp⟩ := z.signs_of_cubic_cap ha hL cap
  obtain ⟨l,r,lr,kl,kr,kp⟩ := BernoulliComparison.curvature_component
    z.continuous_k z.periodic_k hL hn hp
  let w := fun s => z.force s - z.k s ^ 3 / 2
  have dv (s : ℝ) : HasDerivAt z.v (w s) s := by
    apply (z.dv s).congr_deriv
    dsimp only [w,force]
    ring
  have diff (s : ℝ) (hs : s ∈ Ioo l r) : w s + 2/9*z.k s ^ 3 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (kp s hs)
    dsimp only [w]
    linarith only [cap s]
  obtain ⟨vl,vr⟩ := BernoulliComparison.endpoint_slopes lr z.dk dv kl kr kp diff
  obtain ⟨pl,ql⟩ := z.cubic_upper_center ha cap kl vl.ne'
  obtain ⟨pr,qr⟩ := z.cubic_upper_center ha cap kr vr.ne
  let θ := fun s => ∫ t in l..s, z.k t
  have dt (s : ℝ) : HasDerivAt θ (z.k s) s := intervalIntegral.integral_hasDerivAt_right
    (z.continuous_k.intervalIntegrable l s) z.continuous_k.stronglyMeasurable.stronglyMeasurableAtFilter
    z.continuous_k.continuousAt
  let x := fun s => z.q s * cos (θ r / 2 - θ s) + z.p s * sin (θ r / 2 - θ s)
  have dx (s : ℝ) : HasDerivAt x (cos (θ r / 2 - θ s)) s := by
    have du := (dt s).const_sub (θ r / 2)
    apply (((z.dq s).mul du.cos).add ((z.dp s).mul du.sin)).congr_deriv
    ring
  have closed : x l = x r := by simp only [x,ql,pl,qr,pr,zero_mul]
  obtain ⟨_,e⟩ := BernoulliComparison.returning_arc lr dt z.dk dv kp diff
    (by simp [θ]) kl kr dx closed
  refine ⟨l, kl, pl, ql, z.cubic_segment_endpoint lr kl kp ?_⟩
  intro s hs
  have h := e s hs
  dsimp only [w] at h
  linarith only [h]

/-- The pointwise one-sided comparison implies the exact cubic force law
and eliminates the rotation parameter. No bound on bending or length occurs. -/
theorem cubic_upper_equality {a b L : ℝ} (z : PeriodicSupportProfile a b L)
    (ha : 0 < a) (hL : 0 < L)
    (cap : ∀ s, z.k s * z.force s ≤ 5 / 18 * z.k s ^ 4) :
    b = 0 ∧ ∀ s, z.force s = 5 / 18 * z.k s ^ 3 := by
  obtain ⟨_,_,hn,hp⟩ := z.signs_of_cubic_cap ha hL cap
  have b0 := z.cubic_upper_pure hL cap hn hp
  subst b
  obtain ⟨_,kl,pl,ql,vl⟩ := z.calibrated_cubic_slope ha hL cap
  exact ⟨rfl,CenteredMarker.force_of_center_slope z kl pl ql vl⟩

end ClosedSimilarity.PeriodicSupportProfile
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open BernoulliGeometry

/-- Every physical closed similarity profile subject to this pointwise
curvature inequality is a Bernoulli cover about its actual generator center. -/
theorem bernoulli_of_cubic_upper (C : ClosedUnitFrenetCurve) {a b x₀ y₀ : ℝ}
    (shape : ∀ s, C.positionForce s = -a * (-(C.x s - x₀) * C.ty s + (C.y s - y₀) * C.tx s) -
      b * ((C.x s - x₀) * C.tx s + (C.y s - y₀) * C.ty s))
    (cap : ∀ s, C.positionCurvature s * C.positionForce s ≤ 5 / 18 * C.positionCurvature s ^ 4) :
    b = 0 ∧ IsBernoulliCover C a (-a*x₀) (-a*y₀) := by
  let u := C.lowBendingRecenter x₀ y₀
  have ef : u.positionForce = C.positionForce := by rw [u.positionForce_eq,C.positionForce_eq]; rfl
  have law : ∀ s, u.positionForce s = -a * u.normalSupport s - b * u.tangentSupport s :=
    fun s => ef ▸ shape s
  let z := u.centeredSupportProfile law
  have ff (s : ℝ) : z.force s = C.positionForce s := (law s).symm.trans (congrFun ef s)
  have cc (s : ℝ) : z.k s * z.force s ≤ 5 / 18 * z.k s ^ 4 := by
    rw [ff]
    have h := cap s
    rw [C.positionCurvature_eq] at h
    exact h
  obtain ⟨b0,h⟩ := z.cubic_upper_equality (z.dilation_pos C.period_pos) C.period_pos cc
  subst b
  apply C.bernoulli_of_cubic_oscillator a 0 (-a*x₀) (-a*y₀)
  · intro s
    rw [shape]
    dsimp only [normalSupport]
    ring
  intro s
  have eq : C.positionForce s = 5/18*C.k s^3 := (ff s).symm.trans (h s)
  rw [C.positionForce_eq] at eq
  change C.w s + C.k s ^ 3 / 2 = 5 / 18 * C.k s ^ 3 at eq
  rw [show deriv C.k = C.v from funext (fun x => (C.dk x).deriv),(C.dv s).deriv]
  linarith only [eq]


/-- The same physical classification allowing arbitrary translation,
dilation and rotation generator coefficients at input. -/
theorem bernoulli_all_generators_of_cubic_upper (C : ClosedUnitFrenetCurve) {a b vx vy : ℝ}
    (law : ∀ s, C.positionForce s = -a * C.normalSupport s - b * C.tangentSupport s +
      vx * C.ty s - vy * C.tx s)
    (cap : ∀ s, C.positionCurvature s * C.positionForce s ≤ 5 / 18 * C.positionCurvature s ^ 4) :
    0 < a ∧ b = 0 ∧ IsBernoulliCover C a vx vy := by
  by_cases zero : a^2+b^2=0
  · have ha : a=0 := by nlinarith only [zero,sq_nonneg b,sq_nonneg a]
    have hb : b=0 := by nlinarith only [zero,sq_nonneg a,sq_nonneg b]
    exact False.elim (C.no_closed_translator_position_force vx vy (fun s => by
      simpa [ha,hb] using law s))
  let x₀ := (-a*vx-b*vy)/(a^2+b^2)
  let y₀ := (b*vx-a*vy)/(a^2+b^2)
  have shape (s : ℝ) : C.positionForce s = -a * (-(C.x s - x₀) * C.ty s + (C.y s - y₀) * C.tx s) -
      b * ((C.x s - x₀) * C.tx s + (C.y s - y₀) * C.ty s) := by
    rw [law]
    dsimp only [normalSupport,tangentSupport,x₀,y₀]
    field_simp [zero]
    ring
  obtain ⟨b0,cover⟩ := C.bernoulli_of_cubic_upper shape cap
  have ha : 0 < a := by
    obtain ⟨_,d,_,_,hd,_,_,eq,_⟩ := cover
    exact pos_of_mul_pos_left (by linarith only [eq] : 0 < a*d^4) (pow_pos hd 4).le
  refine ⟨ha,b0,?_⟩
  have ex : -a*x₀ = vx := by dsimp only [x₀]; rw [b0]; field_simp; ring
  have ey : -a*y₀ = vy := by dsimp only [y₀]; rw [b0]; field_simp; ring
  rw [ex,ey] at cover
  exact cover

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.bernoulli_all_generators_of_cubic_upper
