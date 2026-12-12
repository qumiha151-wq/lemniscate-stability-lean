import SolitonClassification.ArcGeometry
import SolitonClassification.ArcZero

noncomputable section
open Set Real
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open BernoulliGeometry BernAdj

/-- Every physical closed similarity profile subject to the reverse
inequality is a Bernoulli cover at any energy and multiplicity
when its curvature is nonconstant. -/
theorem bernoulli_of_global_cubic_lower (C : ClosedUnitFrenetCurve) {a b x₀ y₀ : ℝ}
    (shape : ∀ s, C.positionForce s = -a * (-(C.x s - x₀) * C.ty s + (C.y s - y₀) * C.tx s) -
      b * ((C.x s - x₀) * C.tx s + (C.y s - y₀) * C.ty s))
    (cap : ∀ s, 5 / 18 * C.positionCurvature s ^ 4 ≤ C.positionCurvature s * C.positionForce s)
    (nc : ¬∃ K, ∀ s, C.positionCurvature s = K) :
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
  rw [C.positionCurvature_eq] at nc
  have ncz : ¬∃ K, ∀ s, z.k s = K := nc
  have align (s : ℝ) (_ : |z.k s| < 1) : 0 ≤ z.k s * z.force s :=
    (show 0 ≤ 5 / 18 * z.k s ^ 4 by positivity).trans (cc s)
  have ha := z.dilation_pos C.period_pos
  have b0 := (z.aligned_noncircle_center ha C.period_pos (by norm_num : (0:ℝ) < 1) align ncz).1
  subst b
  obtain ⟨A,_,kl,pl,ql,yl⟩ := arc_geometry z ha C.period_pos cc ncz
  have slope : z.v A.l ^ 2 = 6*a/5 := by linarith only [yl,arc_zero A]
  have h := CenteredMarker.force_of_center_slope z kl pl ql slope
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

theorem bernoulli_all_generators_of_global_cubic_lower (C : ClosedUnitFrenetCurve) {a b vx vy : ℝ}
    (law : ∀ s, C.positionForce s = -a * C.normalSupport s - b * C.tangentSupport s +
      vx * C.ty s - vy * C.tx s)
    (cap : ∀ s, 5 / 18 * C.positionCurvature s ^ 4 ≤ C.positionCurvature s * C.positionForce s)
    (nc : ¬∃ K, ∀ s, C.positionCurvature s = K) :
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
  obtain ⟨b0,cover⟩ := C.bernoulli_of_global_cubic_lower shape cap nc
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

/-- Any remaining noncircular similarity profile must have an open arc on each side of the cubic threshold. -/
theorem global_cubic_excursions (C : ClosedUnitFrenetCurve) {a b vx vy : ℝ}
    (law : ∀ s, C.positionForce s = -a * C.normalSupport s - b * C.tangentSupport s +
      vx * C.ty s - vy * C.tx s)
    (nc : ¬∃ K, ∀ s, C.positionCurvature s = K)
    (notBernoulli : ¬IsBernoulliCover C a vx vy) :
    (∃ u, ∀ᶠ s in 𝓝 u, C.positionCurvature s * C.positionForce s < 5 / 18 * C.positionCurvature s ^ 4) ∧
    (∃ v, ∀ᶠ s in 𝓝 v, 5 / 18 * C.positionCurvature s ^ 4 < C.positionCurvature s * C.positionForce s) := by
  have ck : Continuous C.positionCurvature := by rw [C.positionCurvature_eq]; exact C.continuous_k
  have cf : Continuous C.positionForce := by rw [C.positionForce_eq]; exact C.continuous_force
  have left : Continuous (fun s => C.positionCurvature s * C.positionForce s) := ck.mul cf
  have right : Continuous (fun s => 5 / 18 * C.positionCurvature s ^ 4) := (ck.pow 4).const_mul _
  have low : ∃ s, C.positionCurvature s * C.positionForce s < 5 / 18 * C.positionCurvature s ^ 4 := by
    by_contra! none
    exact notBernoulli (C.bernoulli_all_generators_of_global_cubic_lower law none nc).2.2
  have high : ∃ s, 5 / 18 * C.positionCurvature s ^ 4 < C.positionCurvature s * C.positionForce s := by
    by_contra! none
    exact notBernoulli (C.bernoulli_all_generators_of_cubic_upper law none).2.2
  obtain ⟨u,hu⟩ := low
  obtain ⟨v,hv⟩ := high
  exact ⟨⟨u,left.continuousAt.eventually_lt right.continuousAt hu⟩,
    ⟨v,right.continuousAt.eventually_lt left.continuousAt hv⟩⟩


/-- Classification of the union of both one-sided comparison classes,
without imposing any symmetry, energy, turning or covering restrictions. -/
theorem global_cubic_alternatives (C : ClosedUnitFrenetCurve) {a b vx vy : ℝ}
    (law : ∀ s, C.positionForce s = -a * C.normalSupport s - b * C.tangentSupport s +
      vx * C.ty s - vy * C.tx s)
    (comparison :
      (∀ s, C.positionCurvature s * C.positionForce s ≤ 5 / 18 * C.positionCurvature s ^ 4) ∨
      (∀ s, 5 / 18 * C.positionCurvature s ^ 4 ≤ C.positionCurvature s * C.positionForce s)) :
    (∃ (K : ℝ) (O A : ℂ), K ≠ 0 ∧ A ≠ 0 ∧ ∀ s : ℝ,
      (C.x s : ℂ) + (C.y s : ℂ) * Complex.I =
        O + A * Complex.exp (((K*s : ℝ) : ℂ) * Complex.I)) ∨
    (0 < a ∧ b = 0 ∧ IsBernoulliCover C a vx vy) := by
  rcases comparison with upper|lower
  · exact Or.inr (C.bernoulli_all_generators_of_cubic_upper law upper)
  by_cases circle : ∃ K, ∀ s, C.positionCurvature s = K
  · obtain ⟨K,hk⟩ := circle
    rw [C.positionCurvature_eq] at hk
    have kn : K ≠ 0 := by
      intro hz
      have ks : ∀ s, C.k s = 0 := fun s => (hk s).trans hz
      have vk : ∀ s, C.v s = 0 := by
        intro s
        have z0 : HasDerivAt C.k 0 s := by
          rw [show C.k = fun _ => 0 from funext ks]
          exact hasDerivAt_const s (0:ℝ)
        exact (C.dk s).unique z0
      have wk : ∀ s, C.w s = 0 := by
        intro s
        have z0 : HasDerivAt C.v 0 s := by
          rw [show C.v = fun _ => 0 from funext vk]
          exact hasDerivAt_const s (0:ℝ)
        exact (C.dv s).unique z0
      apply C.no_closed_translator_position_force 0 0
      intro s
      rw [C.positionForce_eq]
      change C.w s + C.k s ^ 3 / 2 = _
      rw [ks,wk]
      ring
    obtain ⟨O,A,na,rep⟩ := C.low_bending_circle_parametrization K kn hk
    exact Or.inl ⟨K,O,A,kn,na,rep⟩
  exact Or.inr (C.bernoulli_all_generators_of_global_cubic_lower law lower circle)

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.global_cubic_excursions

#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.global_cubic_alternatives
