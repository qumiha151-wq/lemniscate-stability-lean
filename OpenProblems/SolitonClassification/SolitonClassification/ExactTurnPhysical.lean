import SolitonClassification.ExactTurnMarker

noncomputable section
open Set Real
namespace ClosedSimilarity.PeriodicSupportProfile

private def plane_mirror {a L : ℝ} (z : PeriodicSupportProfile a 0 L) : PeriodicSupportProfile a 0 L where
  k s := -z.k s
  v s := -z.v s
  p s := -z.p s
  q := z.q
  dk s := (z.dk s).neg
  dv s := by apply (z.dv s).neg.congr_deriv; ring
  dp s := by apply (z.dp s).neg.congr_deriv; ring
  dq s := by apply (z.dq s).congr_deriv; ring
  periodic_k s := congrArg Neg.neg (z.periodic_k s)
  periodic_v s := congrArg Neg.neg (z.periodic_v s)
  periodic_p s := congrArg Neg.neg (z.periodic_p s)
  periodic_q := z.periodic_q

theorem either_exact_turn {a L l r : ℝ} (z : PeriodicSupportProfile a 0 L)
    (hL : 0 < L) (lr : l < r)
    (kl : z.k l = 0) (kr : z.k r = 0) (fl : z.force l = 0) (fr : z.force r = 0)
    (arc : ((∀ s ∈ Ioo l r, 0 ≤ z.k s) ∧ (∫ s in l..r,z.k s) = 3 * π / 2) ∨
      ((∀ s ∈ Ioo l r, z.k s ≤ 0) ∧ (∫ s in l..r,z.k s) = -(3 * π / 2))) :
    z.p l = 0 ∧ z.q l = 0 ∧ z.v l ^ 2 = 6 * a / 5 := by
  have ha := z.dilation_pos hL
  rcases arc with ⟨kn,turn⟩|⟨kn,turn⟩
  · exact z.centered_exact_turn ha hL lr kl kr fl fr kn turn
  have ff (s : ℝ) : z.plane_mirror.force s = -z.force s := by
    dsimp only [plane_mirror,force]; ring
  have eq := z.plane_mirror.centered_exact_turn ha hL lr
    (by simp [plane_mirror,kl]) (by simp [plane_mirror,kr])
    (by rw [ff,fl,neg_zero]) (by rw [ff,fr,neg_zero])
    (fun s hs => neg_nonneg.mpr (kn s hs))
    (by simp only [plane_mirror,intervalIntegral.integral_neg,turn,neg_neg])
  simpa only [plane_mirror,neg_eq_zero,neg_sq] using eq

end ClosedSimilarity.PeriodicSupportProfile
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open BernoulliGeometry

/-- One arc of turn ±3π/2 between joint curvature and force zeros identifies
the entire pure similarity profile. No center visits are assumed. -/
theorem bernoulli_of_exact_turn (C : ClosedUnitFrenetCurve) {a vx vy l r : ℝ}
    (law : ∀ s, C.positionForce s = -a * C.normalSupport s + vx * C.ty s - vy * C.tx s)
    (lr : l < r)
    (kl : C.positionCurvature l = 0) (kr : C.positionCurvature r = 0)
    (fl : C.positionForce l = 0) (fr : C.positionForce r = 0)
    (arc : ((∀ s ∈ Ioo l r, 0 ≤ C.positionCurvature s) ∧
      (∫ s in l..r,C.positionCurvature s) = 3 * π / 2) ∨
      ((∀ s ∈ Ioo l r, C.positionCurvature s ≤ 0) ∧
      (∫ s in l..r,C.positionCurvature s) = -(3 * π / 2))) :
    0 < a ∧ IsBernoulliCover C a vx vy := by
  have nz : a ≠ 0 := by
    intro h
    exact C.no_closed_translator_position_force vx vy (fun s => by simpa [h] using law s)
  let g := C.lowBendingRecenter (-vx/a) (-vy/a)
  have ef : g.positionForce = C.positionForce := by rw [g.positionForce_eq,C.positionForce_eq]; rfl
  have shape (s : ℝ) : g.positionForce s = -a * g.normalSupport s - 0 * g.tangentSupport s := by
    rw [ef,law]
    dsimp only [g,lowBendingRecenter,normalSupport,tangentSupport]
    field_simp [nz]
    ring
  let z := g.centeredSupportProfile shape
  have ff (s : ℝ) : z.force s = C.positionForce s := (shape s).symm.trans (congrFun ef s)
  rw [C.positionCurvature_eq] at kl kr arc
  obtain ⟨pl,ql,vl⟩ := z.either_exact_turn C.period_pos lr kl kr
    (by rw [ff,fl]) (by rw [ff,fr]) arc
  have h := CenteredMarker.force_of_center_slope z kl pl ql vl
  refine ⟨z.dilation_pos C.period_pos,(C.bernoulli_of_cubic_oscillator a 0 vx vy ?_ ?_).2⟩
  · intro s
    rw [law,zero_mul,sub_zero]
  intro s
  have eq : C.positionForce s = 5/18*C.k s^3 := (ff s).symm.trans (h s)
  rw [C.positionForce_eq] at eq
  change C.w s + C.k s ^ 3 / 2 = 5 / 18 * C.k s ^ 3 at eq
  rw [show deriv C.k = C.v from funext (fun x => (C.dk x).deriv),(C.dv s).deriv]
  linarith only [eq]

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.bernoulli_of_exact_turn
