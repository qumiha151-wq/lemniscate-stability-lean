import SolitonClassification.RotationReturnBounds

noncomputable section
open MeasureTheory Set Real
namespace ClosedSimilarity

/-- Physical arclength form of the estimates on the centered return.
The dimensionless bending is E, and b / a is the normalized pitch. -/
def ReturnEstimates (a b l r : ℝ) (k f P Q : ℝ → ℝ) : Prop :=
  let d := r-l
  let E := d*(∫ s in l..r,k s^2)
  let N := ∫ s in l..r,P s^2
  let R := ∫ s in l..r,Q s^2
  0 < a ∧ 0 < d ∧ E ≤ 9 * π ∧
    (∫ s in l..r,f s*Q s) = 0 ∧
    (∫ s in l..r,f s^2) = a*(∫ s in l..r,k s^2)/2 ∧
    (∫ s in l..r,f s*k s) = a*d ∧
    a*d^4 ≤ E^2 / 2 ∧ E^2 / 2 < 400 ∧
    b/a * R = (∫ s in l..r,(-P s)*Q s) ∧
    0.0695^2*d^3 < R ∧ N ≤ 2.71^2*R

namespace PeriodicSupportProfile

theorem centered_return_estimates {a b L l : ℝ} (z : PeriodicSupportProfile a b L)
    (hL : 0 < L) (kl : z.k l = 0) (pl : z.p l = 0) (ql : z.q l = 0)
    (energy : L * (∫ s in (0:ℝ)..L,z.k s ^ 2) ≤ 36 * π) :
    ReturnEstimates a b l (l+L/2) z.k z.force z.p z.q := by
  let r := l+L/2
  have ha := z.dilation_pos hL
  have lr : l < r := by dsimp [r]; linarith
  have dp := sub_pos.mpr lr
  have ⟨kr,pr,qr⟩ := z.centered_half_marker kl pl ql
  have ⟨torque,bend,len,pitch⟩ := z.return_rotation_moments ha kl kr pl ql pr qr
  have scale := z.return_scale_bound ha lr kl kr pl ql pr qr
  have sub : (r-l)*(∫ s in l..r,z.k s^2) ≤ 9*π := by
    rw [z.half_square_integral kl pl ql] at energy
    dsimp only [r]
    linarith only [energy]
  have rbound := z.return_support_bounds lr pl ql pr qr sub
  refine ⟨ha,dp,sub,torque,bend,len,scale,?_,pitch,rbound⟩
  have bp : 0 ≤ ∫ s in l..r,z.k s^2 := intervalIntegral.integral_nonneg lr.le (fun s _ => sq_nonneg _)
  have p := pow_le_pow_left₀ (mul_nonneg dp.le bp) (sub.trans (by linarith only [pi_lt_d4] : 9 * π ≤ 28.28)) 2
  change ((r-l)*(∫ s in l..r,z.k s^2))^2 / 2 < 400
  linarith only [p]

end PeriodicSupportProfile
namespace ClosedUnitFrenetCurve

/-- Any physical similarity law centered at the marked inflection,
with arbitrary rotation and dilation coefficients. -/
theorem rotation_return_estimates (C : ClosedUnitFrenetCurve) {a b x₀ y₀ l : ℝ}
    (shape : ∀ s, C.positionForce s = -a * (-(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s) -
      b * ((C.x s-x₀)*C.tx s+(C.y s-y₀)*C.ty s))
    (kl : C.positionCurvature l = 0) (xl : C.x l = x₀) (yl : C.y l = y₀)
    (energy : C.period * (∫ s in (0:ℝ)..C.period,C.positionCurvature s ^ 2) ≤ 36 * π) :
    ReturnEstimates a b l (l+C.period/2) C.positionCurvature C.positionForce
      (fun s => -(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s)
      (fun s => (C.x s-x₀)*C.tx s+(C.y s-y₀)*C.ty s) := by
  let u := C.lowBendingRecenter x₀ y₀
  have ef : u.positionForce = C.positionForce := by rw [u.positionForce_eq,C.positionForce_eq]; rfl
  have law : ∀ s, u.positionForce s = -a*u.normalSupport s - b*u.tangentSupport s :=
    fun s => ef ▸ shape s
  let z := u.centeredSupportProfile law
  have ff : z.force = C.positionForce := funext fun s => (law s).symm.trans (congrFun ef s)
  have pl : z.p l = 0 := by
    change -(C.x l-x₀)*C.ty l + (C.y l-y₀)*C.tx l = 0
    simp [xl,yl]
  have ql : z.q l = 0 := by
    change (C.x l-x₀)*C.tx l + (C.y l-y₀)*C.ty l = 0
    simp [xl,yl]
  rw [C.positionCurvature_eq] at kl energy ⊢
  rw [←ff]
  exact z.centered_return_estimates C.period_pos kl pl ql energy

end ClosedUnitFrenetCurve
end ClosedSimilarity
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.rotation_return_estimates
