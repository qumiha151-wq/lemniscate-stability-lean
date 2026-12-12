import SolitonClassification.AngleSymmetrySupport
import SolitonClassification.TurnBandPhysical

noncomputable section
open Real MeasureTheory Set
namespace ClosedSimilarity.ClosedUnitFrenetCurve
variable (C : ClosedUnitFrenetCurve) {a b x₀ y₀ : ℝ}

private theorem profile_at_center
    (shape : ∀ s, C.positionForce s = -a * (-(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s) -
      b * ((C.x s-x₀)*C.tx s+(C.y s-y₀)*C.ty s)) :
    ∃ z : PeriodicSupportProfile a b C.period, z.k = C.positionCurvature ∧
      z.p = (fun s => -(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s) ∧
      z.q = (fun s => (C.x s-x₀)*C.tx s+(C.y s-y₀)*C.ty s) := by
  let u := C.lowBendingRecenter x₀ y₀
  have ef : u.positionForce = C.positionForce := by rw [u.positionForce_eq,C.positionForce_eq]; rfl
  have law : ∀ s, u.positionForce s = -a*u.normalSupport s - b*u.tangentSupport s :=
    fun s => ef ▸ shape s
  exact ⟨u.centeredSupportProfile law,C.positionCurvature_eq.symm,rfl,rfl⟩

/-- A reflection through a line containing (x₀,y₀), represented by
the orthogonal matrix with rows (u,v) and (v,-u). -/
def ReflectionShift (x₀ y₀ d : ℝ) : Prop :=
  ∃ u v : ℝ, u^2 + v^2 = 1 ∧ ∀ s,
    C.x (s+d)-x₀ = u*(C.x s-x₀) + v*(C.y s-y₀) ∧
    C.y (s+d)-y₀ = v*(C.x s-x₀) - u*(C.y s-y₀)

/-- A positive shift reversing curvature gives a fixed physical reflection
through the similarity center and eliminates angular velocity. -/
theorem reflection_of_curvature_shift {d : ℝ}
    (shape : ∀ s, C.positionForce s = -a * (-(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s) -
      b * ((C.x s-x₀)*C.tx s+(C.y s-y₀)*C.ty s))
    (hd : 0 < d) (shift : ∀ s,C.positionCurvature (s+d) = -C.positionCurvature s) :
    b = 0 ∧ C.ReflectionShift x₀ y₀ d := by
  obtain ⟨z,zk,zp,zq⟩ := C.profile_at_center shape
  obtain ⟨hb,sup⟩ := z.support_of_anti_shift C.period_pos hd (by rw [zk];exact shift)
  rw [C.positionCurvature_eq] at shift
  let U := fun s => C.tx s*C.tx (s+d)-C.ty s*C.ty (s+d)
  let V := fun s => C.ty s*C.tx (s+d)+C.tx s*C.ty (s+d)
  have add (s : ℝ) : HasDerivAt (fun t => t+d) 1 s := (hasDerivAt_id' s).add_const _
  have dx (s : ℝ) : HasDerivAt (fun t => C.tx (t+d)) (C.k s*C.ty (s+d)) s := by
    apply ((C.dtx (s+d)).comp s (add s)).congr_deriv
    rw [shift];ring
  have dy (s : ℝ) : HasDerivAt (fun t => C.ty (t+d)) (-C.k s*C.tx (s+d)) s := by
    apply ((C.dty (s+d)).comp s (add s)).congr_deriv
    rw [shift];ring
  have du (s : ℝ) : HasDerivAt U 0 s := by
    apply (((C.dtx s).mul (dx s)).sub ((C.dty s).mul (dy s))).congr_deriv
    ring
  have dv (s : ℝ) : HasDerivAt V 0 s := by
    apply (((C.dty s).mul (dx s)).add ((C.dtx s).mul (dy s))).congr_deriv
    ring
  refine ⟨hb,U 0,V 0,?_,fun s => ?_⟩
  · dsimp only [U,V]
    linear_combination (C.tx (0+d)^2+C.ty (0+d)^2)*C.unit 0 + C.unit (0+d)
  · rw [is_const_of_deriv_eq_zero (fun t => (du t).differentiableAt) (fun t => (du t).deriv) 0 s,
      is_const_of_deriv_eq_zero (fun t => (dv t).differentiableAt) (fun t => (dv t).deriv) 0 s]
    obtain ⟨p,q⟩ := sup s
    rw [zp] at p
    rw [zq] at q
    dsimp only [U,V]
    constructor
    · linear_combination -C.ty (s+d)*p + C.tx (s+d)*q - (C.x (s+d)-x₀)*C.unit (s+d)
    · linear_combination C.tx (s+d)*p + C.ty (s+d)*q - (C.y (s+d)-y₀)*C.unit (s+d)

/-- A centered inflection is equivalent to reflection-even tangent angle.
There is no restriction on energy, rotation, the lift or its additive constant. -/
theorem center_iff_even_angle {l : ℝ} {θ : ℝ → ℝ}
    (shape : ∀ s, C.positionForce s = -a * (-(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s) -
      b * ((C.x s-x₀)*C.tx s+(C.y s-y₀)*C.ty s))
    (angle : ∀ s, HasDerivAt θ (C.positionCurvature s) s) :
    (C.positionCurvature l = 0 ∧ C.x l = x₀ ∧ C.y l = y₀) ↔
    ∀ s,θ (2*l-s) = θ s := by
  obtain ⟨z,zk,zp,zq⟩ := C.profile_at_center shape
  rw [←zk] at angle ⊢
  have dr (s : ℝ) : HasDerivAt (fun t => θ (2*l-t)) (-z.k (2*l-s)) s := by
    apply ((angle (2*l-s)).comp s ((hasDerivAt_id' s).const_sub (2*l))).congr_deriv
    ring
  constructor
  · rintro ⟨kl,xl,yl⟩
    have pl : z.p l = 0 := by rw [zp];simp [xl,yl]
    have ql : z.q l = 0 := by rw [zq];simp [xl,yl]
    have d (s : ℝ) : HasDerivAt (fun t => θ (2*l-t)-θ t) 0 s := by
      apply ((dr s).sub (angle s)).congr_deriv
      rw [(z.centered_inflection_reflection l kl pl ql s).1];ring
    intro s
    have h := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) s l
    rw [show 2*l-l=l by ring,sub_self] at h
    exact sub_eq_zero.mp h
  · intro even
    have rev (s : ℝ) : z.k (2*l-s) = -z.k s := by
      have h := dr s
      simp_rw [even] at h
      linarith only [h.unique (angle s)]
    obtain ⟨kl,pl,ql⟩ := z.center_of_odd_curvature C.period_pos rev
    rw [zp] at pl
    rw [zq] at ql
    refine ⟨kl,?_,?_⟩
    · linear_combination -C.ty l*pl + C.tx l*ql - (C.x l-x₀)*C.unit l
    · linear_combination C.tx l*pl + C.ty l*ql - (C.y l-y₀)*C.unit l

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.reflection_of_curvature_shift
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.center_iff_even_angle
