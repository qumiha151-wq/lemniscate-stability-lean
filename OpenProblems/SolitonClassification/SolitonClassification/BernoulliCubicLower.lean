import SolitonClassification.BernoulliTurnGap

noncomputable section
open Set Real
namespace ClosedSimilarity.PeriodicSupportProfile

theorem cubic_lower_equality {a L : ℝ} (z : PeriodicSupportProfile a 0 L)
    (ha : 0 < a) (hL : 0 < L)
    (cap : ∀ s, 5 / 18 * z.k s ^ 4 ≤ z.k s * z.force s)
    (nc : ¬∃ K, ∀ s, z.k s = K)
    (energy : L * (∫ s in (0:ℝ)..L,z.k s ^ 2) ≤ 36 * π ^ 2) :
    ∀ s, z.force s = 5 / 18 * z.k s ^ 3 := by
  have align (s : ℝ) : 0 ≤ z.k s * z.force s :=
    (show 0 ≤ 5 / 18 * z.k s ^ 4 by positivity).trans (cap s)
  obtain ⟨l,r,lr,rL,kl,kr,pl,ql,pr,qr,vr,inside⟩ := z.nonnegative_leaf ha hL align nc
  let w := fun s => z.force s - z.k s ^ 3 / 2
  have dv (s : ℝ) : HasDerivAt z.v (w s) s := by
    apply (z.dv s).congr_deriv
    dsimp only [w,force]
    ring
  have kn (s : ℝ) (hs : s ∈ Ioo l r) := (inside s hs).1
  have diff (s : ℝ) (hs : s ∈ Ioo l r) : 0 ≤ w s + 2/9*z.k s ^ 3 := by
    rcases (kn s hs).eq_or_lt with zero|pos
    · have fs := (inside s hs).2
      dsimp only [w]
      rw [←zero] at fs ⊢
      linarith
    apply nonneg_of_mul_nonneg_right _ pos
    dsimp only [w]
    linarith only [cap s]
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
  have sm := z.leaf_angle_strict inside dt
  have short : θ r < 3 * Real.pi := z.leaf_turn_short hL lr rL kl pl ql energy
  obtain ⟨_,e⟩ := BernoulliComparison.reverse_returning_arc lr dt z.dk dv sm kn vr short diff
    (by simp [θ]) kl kr dx closed
  have cubic (s : ℝ) (hs : s ∈ Ioo l r) : z.force s = 5 / 18 * z.k s ^ 3 := by
    have h := e s hs
    dsimp only [w] at h
    linarith only [h]
  have kp (s : ℝ) (hs : s ∈ Ioo l r) : 0 < z.k s := by
    apply lt_of_le_of_ne (kn s hs)
    intro he
    have pos := (inside s hs).2
    rw [cubic s hs,←he] at pos
    norm_num at pos
  have slope := z.cubic_segment_endpoint lr kl kp cubic
  exact CenteredMarker.force_of_center_slope z kl pl ql slope

end ClosedSimilarity.PeriodicSupportProfile
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open BernoulliGeometry

/-- Every physical closed similarity profile subject to the reverse
inequality below 36 pi squared, including its endpoint, is a Bernoulli cover
when its curvature is nonconstant. -/
theorem bernoulli_of_cubic_lower (C : ClosedUnitFrenetCurve) {a b x₀ y₀ : ℝ}
    (shape : ∀ s, C.positionForce s = -a * (-(C.x s - x₀) * C.ty s + (C.y s - y₀) * C.tx s) -
      b * ((C.x s - x₀) * C.tx s + (C.y s - y₀) * C.ty s))
    (cap : ∀ s, 5 / 18 * C.positionCurvature s ^ 4 ≤ C.positionCurvature s * C.positionForce s)
    (nc : ¬∃ K, ∀ s, C.positionCurvature s = K)
    (energy : C.period * (∫ s in (0:ℝ)..C.period,C.positionCurvature s ^ 2) ≤ 36 * π ^ 2) :
    b = 0 ∧ IsBernoulliCover C a (-a*x₀) (-a*y₀) := by
  let u := C.lowBendingRecenter x₀ y₀
  have ef : u.positionForce = C.positionForce := by rw [u.positionForce_eq,C.positionForce_eq]; rfl
  have law : ∀ s, u.positionForce s = -a * u.normalSupport s - b * u.tangentSupport s :=
    fun s => ef ▸ shape s
  let z := u.centeredSupportProfile law
  have ff (s : ℝ) : z.force s = C.positionForce s := (law s).symm.trans (congrFun ef s)
  have cc (s : ℝ) : 5 / 18 * z.k s ^ 4 ≤ z.k s * z.force s := by
    rw [ff]
    have h := cap s
    rw [C.positionCurvature_eq] at h
    exact h
  rw [C.positionCurvature_eq] at nc energy
  have ncz : ¬∃ K, ∀ s, z.k s = K := nc
  have align (s : ℝ) (_ : |z.k s| < 1) : 0 ≤ z.k s * z.force s :=
    (show 0 ≤ 5 / 18 * z.k s ^ 4 by positivity).trans (cc s)
  have ha := z.dilation_pos C.period_pos
  have b0 := (z.aligned_noncircle_center ha C.period_pos (by norm_num : (0:ℝ) < 1) align ncz).1
  subst b
  have h := z.cubic_lower_equality ha C.period_pos cc ncz energy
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

theorem bernoulli_all_generators_of_cubic_lower (C : ClosedUnitFrenetCurve) {a b vx vy : ℝ}
    (law : ∀ s, C.positionForce s = -a * C.normalSupport s - b * C.tangentSupport s +
      vx * C.ty s - vy * C.tx s)
    (cap : ∀ s, 5 / 18 * C.positionCurvature s ^ 4 ≤ C.positionCurvature s * C.positionForce s)
    (nc : ¬∃ K, ∀ s, C.positionCurvature s = K)
    (energy : C.period * (∫ s in (0:ℝ)..C.period,C.positionCurvature s ^ 2) ≤ 36 * π ^ 2) :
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
  obtain ⟨b0,cover⟩ := C.bernoulli_of_cubic_lower shape cap nc energy
  have ha : 0 < a := by
    obtain ⟨_,d,_,_,hd,_,_,eq,_⟩ := cover
    exact pos_of_mul_pos_left (by linarith only [eq] : 0 < a*d^4) (pow_pos hd 4).le
  refine ⟨ha,b0,?_⟩
  have ex : -a*x₀ = vx := by dsimp only [x₀]; rw [b0]; field_simp; ring
  have ey : -a*y₀ = vy := by dsimp only [y₀]; rw [b0]; field_simp; ring
  rw [ex,ey] at cover
  exact cover


open Filter
open scoped Topology

/-- Any remaining noncircular similarity profile in the full range
U ≤ 36 π² must have an open arc on each side of the cubic threshold. -/
theorem both_cubic_excursions (C : ClosedUnitFrenetCurve) {a b vx vy : ℝ}
    (law : ∀ s, C.positionForce s = -a * C.normalSupport s - b * C.tangentSupport s +
      vx * C.ty s - vy * C.tx s)
    (nc : ¬∃ K, ∀ s, C.positionCurvature s = K)
    (notBernoulli : ¬IsBernoulliCover C a vx vy)
    (energy : C.period * (∫ s in (0:ℝ)..C.period,C.positionCurvature s ^ 2) ≤ 36 * π ^ 2) :
    (∃ u, ∀ᶠ s in 𝓝 u, C.positionCurvature s * C.positionForce s < 5 / 18 * C.positionCurvature s ^ 4) ∧
    (∃ v, ∀ᶠ s in 𝓝 v, 5 / 18 * C.positionCurvature s ^ 4 < C.positionCurvature s * C.positionForce s) := by
  have ck : Continuous C.positionCurvature := by rw [C.positionCurvature_eq]; exact C.continuous_k
  have cf : Continuous C.positionForce := by rw [C.positionForce_eq]; exact C.continuous_force
  have left : Continuous (fun s => C.positionCurvature s * C.positionForce s) := ck.mul cf
  have right : Continuous (fun s => 5 / 18 * C.positionCurvature s ^ 4) := (ck.pow 4).const_mul _
  have low : ∃ s, C.positionCurvature s * C.positionForce s < 5 / 18 * C.positionCurvature s ^ 4 := by
    by_contra! none
    exact notBernoulli (C.bernoulli_all_generators_of_cubic_lower law none nc energy).2.2
  have high : ∃ s, 5 / 18 * C.positionCurvature s ^ 4 < C.positionCurvature s * C.positionForce s := by
    by_contra! none
    exact notBernoulli (C.bernoulli_all_generators_of_cubic_upper law none).2.2
  obtain ⟨u,hu⟩ := low
  obtain ⟨v,hv⟩ := high
  exact ⟨⟨u,left.continuousAt.eventually_lt right.continuousAt hu⟩,
    ⟨v,right.continuousAt.eventually_lt left.continuousAt hv⟩⟩

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.both_cubic_excursions
