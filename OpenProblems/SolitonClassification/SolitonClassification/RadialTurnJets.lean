import SolitonClassification.OneSignCurvature
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Physical curvature and squared-radius derivatives at radial turns.
The zeroth period is allowed, so whole trajectories need no positive period. -/
noncomputable section
namespace ClosedSimilarity.RadialTurns
variable {a b L : ℝ} (u : PeriodicSupportProfile a b L)

private def radius0 (t : ℝ) : ℝ :=
  u.p t^2 + u.q t^2

private def radius1 (t : ℝ) : ℝ :=
  (2 : ℝ) * u.q t

private def radius2 (t : ℝ) : ℝ :=
  (2 : ℝ) * u.k t * u.p t + (2 : ℝ)

private def radius3 (t : ℝ) : ℝ :=
  (-2 : ℝ) * u.k t^2 * u.q t + (2 : ℝ) * u.v t * u.p t

private def radius4 (t : ℝ) : ℝ :=
  (-3 : ℝ) * u.k t^3 * u.p t + (-2 : ℝ) * u.k t^2 + (-6 : ℝ) * u.k t * u.v t * u.q t + (-2 : ℝ) * a * u.p t^2 + (-2 : ℝ) * b * u.p t * u.q t

private def radius5 (t : ℝ) : ℝ :=
  (6 : ℝ) * u.k t^4 * u.q t + (-15 : ℝ) * u.k t^2 * u.v t * u.p t + (-10 : ℝ) * u.k t * u.v t + (-2 : ℝ) * b * u.k t * u.p t^2 + (10 : ℝ) * a * u.k t * u.p t * u.q t + (8 : ℝ) * b * u.k t * u.q t^2 + (-6 : ℝ) * u.v t^2 * u.q t + (-2 : ℝ) * b * u.p t

private def radius6 (t : ℝ) : ℝ :=
  (27 / 2 : ℝ) * u.k t^5 * u.p t + (11 : ℝ) * u.k t^4 + (45 : ℝ) * u.k t^3 * u.v t * u.q t + (25 : ℝ) * a * u.k t^2 * u.p t^2 + (35 : ℝ) * b * u.k t^2 * u.p t * u.q t + (-10 : ℝ) * a * u.k t^2 * u.q t^2 + (-36 : ℝ) * u.k t * u.v t^2 * u.p t + (20 : ℝ) * a * u.k t * u.p t + (28 : ℝ) * b * u.k t * u.q t + (-16 : ℝ) * u.v t^2 + (-2 : ℝ) * b * u.v t * u.p t^2 + (22 : ℝ) * a * u.v t * u.p t * u.q t + (20 : ℝ) * b * u.v t * u.q t^2

private def radius7 (t : ℝ) : ℝ :=
  (-36 : ℝ) * u.k t^6 * u.q t + (297 / 2 : ℝ) * u.k t^4 * u.v t * u.p t + (105 : ℝ) * u.k t^3 * u.v t + (36 : ℝ) * b * u.k t^3 * u.p t^2 + (-126 : ℝ) * a * u.k t^3 * u.p t * u.q t + (-90 : ℝ) * b * u.k t^3 * u.q t^2 + (171 : ℝ) * u.k t^2 * u.v t^2 * u.q t + (63 : ℝ) * b * u.k t^2 * u.p t + (-40 : ℝ) * a * u.k t^2 * u.q t + (144 : ℝ) * a * u.k t * u.v t * u.p t^2 + (186 : ℝ) * b * u.k t * u.v t * u.p t * u.q t + (-42 : ℝ) * a * u.k t * u.v t * u.q t^2 + (28 : ℝ) * b * u.k t + (-36 : ℝ) * u.v t^3 * u.p t + (74 : ℝ) * a * u.v t * u.p t + (100 : ℝ) * b * u.v t * u.q t + (2 : ℝ) * a * b * u.p t^3 + (-22 : ℝ) * a^2 * u.p t^2 * u.q t + (2 : ℝ) * b^2 * u.p t^2 * u.q t + (-42 : ℝ) * a * b * u.p t * u.q t^2 + (-20 : ℝ) * b^2 * u.q t^3

private theorem radiusDeriv0 (t : ℝ) : HasDerivAt (radius0 u) (radius1 u t) t := by
  have h0 := ((u.dp t).pow 2)
  have h1 := ((u.dq t).pow 2)
  convert (h0.add h1) using 1 <;> first | rfl | (dsimp [radius0,radius1]; ring)

private theorem radiusDeriv1 (t : ℝ) : HasDerivAt (radius1 u) (radius2 u t) t := by
  have h0 := ((hasDerivAt_const t ((2 : ℝ))).mul (u.dq t))
  convert h0 using 1 <;> first | rfl | (dsimp [radius1,radius2]; ring)

private theorem radiusDeriv2 (t : ℝ) : HasDerivAt (radius2 u) (radius3 u t) t := by
  have h0 := (((hasDerivAt_const t ((2 : ℝ))).mul (u.dk t)).mul (u.dp t))
  have h1 := (hasDerivAt_const t ((2 : ℝ)))
  convert (h0.add h1) using 1 <;> first | rfl | (dsimp [radius2,radius3]; ring)

private theorem radiusDeriv3 (t : ℝ) : HasDerivAt (radius3 u) (radius4 u t) t := by
  have h0 := (((hasDerivAt_const t ((-2 : ℝ))).mul ((u.dk t).pow 2)).mul (u.dq t))
  have h1 := (((hasDerivAt_const t ((2 : ℝ))).mul (u.dv t)).mul (u.dp t))
  convert (h0.add h1) using 1 <;> first | rfl | (dsimp [radius3,radius4]; ring)

private theorem radiusDeriv4 (t : ℝ) : HasDerivAt (radius4 u) (radius5 u t) t := by
  have h0 := (((hasDerivAt_const t ((-3 : ℝ))).mul ((u.dk t).pow 3)).mul (u.dp t))
  have h1 := ((hasDerivAt_const t ((-2 : ℝ))).mul ((u.dk t).pow 2))
  have h2 := ((((hasDerivAt_const t ((-6 : ℝ))).mul (u.dk t)).mul (u.dv t)).mul (u.dq t))
  have h3 := ((hasDerivAt_const t ((-2 : ℝ) * a)).mul ((u.dp t).pow 2))
  have h4 := (((hasDerivAt_const t ((-2 : ℝ) * b)).mul (u.dp t)).mul (u.dq t))
  convert ((((h0.add h1).add h2).add h3).add h4) using 1 <;> first | rfl | (dsimp [radius4,radius5]; ring)

private theorem radiusDeriv5 (t : ℝ) : HasDerivAt (radius5 u) (radius6 u t) t := by
  have h0 := (((hasDerivAt_const t ((6 : ℝ))).mul ((u.dk t).pow 4)).mul (u.dq t))
  have h1 := ((((hasDerivAt_const t ((-15 : ℝ))).mul ((u.dk t).pow 2)).mul (u.dv t)).mul (u.dp t))
  have h2 := (((hasDerivAt_const t ((-10 : ℝ))).mul (u.dk t)).mul (u.dv t))
  have h3 := (((hasDerivAt_const t ((-2 : ℝ) * b)).mul (u.dk t)).mul ((u.dp t).pow 2))
  have h4 := ((((hasDerivAt_const t ((10 : ℝ) * a)).mul (u.dk t)).mul (u.dp t)).mul (u.dq t))
  have h5 := (((hasDerivAt_const t ((8 : ℝ) * b)).mul (u.dk t)).mul ((u.dq t).pow 2))
  have h6 := (((hasDerivAt_const t ((-6 : ℝ))).mul ((u.dv t).pow 2)).mul (u.dq t))
  have h7 := ((hasDerivAt_const t ((-2 : ℝ) * b)).mul (u.dp t))
  convert (((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7) using 1 <;> first | rfl | (dsimp [radius5,radius6]; ring)

private theorem radiusDeriv6 (t : ℝ) : HasDerivAt (radius6 u) (radius7 u t) t := by
  have h0 := (((hasDerivAt_const t ((27 / 2 : ℝ))).mul ((u.dk t).pow 5)).mul (u.dp t))
  have h1 := ((hasDerivAt_const t ((11 : ℝ))).mul ((u.dk t).pow 4))
  have h2 := ((((hasDerivAt_const t ((45 : ℝ))).mul ((u.dk t).pow 3)).mul (u.dv t)).mul (u.dq t))
  have h3 := (((hasDerivAt_const t ((25 : ℝ) * a)).mul ((u.dk t).pow 2)).mul ((u.dp t).pow 2))
  have h4 := ((((hasDerivAt_const t ((35 : ℝ) * b)).mul ((u.dk t).pow 2)).mul (u.dp t)).mul (u.dq t))
  have h5 := (((hasDerivAt_const t ((-10 : ℝ) * a)).mul ((u.dk t).pow 2)).mul ((u.dq t).pow 2))
  have h6 := ((((hasDerivAt_const t ((-36 : ℝ))).mul (u.dk t)).mul ((u.dv t).pow 2)).mul (u.dp t))
  have h7 := (((hasDerivAt_const t ((20 : ℝ) * a)).mul (u.dk t)).mul (u.dp t))
  have h8 := (((hasDerivAt_const t ((28 : ℝ) * b)).mul (u.dk t)).mul (u.dq t))
  have h9 := ((hasDerivAt_const t ((-16 : ℝ))).mul ((u.dv t).pow 2))
  have h10 := (((hasDerivAt_const t ((-2 : ℝ) * b)).mul (u.dv t)).mul ((u.dp t).pow 2))
  have h11 := ((((hasDerivAt_const t ((22 : ℝ) * a)).mul (u.dv t)).mul (u.dp t)).mul (u.dq t))
  have h12 := (((hasDerivAt_const t ((20 : ℝ) * b)).mul (u.dv t)).mul ((u.dq t).pow 2))
  convert ((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12) using 1 <;> first | rfl | (dsimp [radius6,radius7]; ring)

private theorem radiusIter0 : iteratedDeriv 0 (fun t=>u.p t^2+u.q t^2)=radius0 u := by funext t; simp [radius0]
private theorem radiusIter1 : iteratedDeriv 1 (fun t=>u.p t^2+u.q t^2)=radius1 u := by
  rw [show (1:ℕ)=0+1 by decide,iteratedDeriv_succ,radiusIter0]
  exact funext fun t=>(radiusDeriv0 u t).deriv
private theorem radiusIter2 : iteratedDeriv 2 (fun t=>u.p t^2+u.q t^2)=radius2 u := by
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,radiusIter1]
  exact funext fun t=>(radiusDeriv1 u t).deriv
private theorem radiusIter3 : iteratedDeriv 3 (fun t=>u.p t^2+u.q t^2)=radius3 u := by
  rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ,radiusIter2]
  exact funext fun t=>(radiusDeriv2 u t).deriv
private theorem radiusIter4 : iteratedDeriv 4 (fun t=>u.p t^2+u.q t^2)=radius4 u := by
  rw [show (4:ℕ)=3+1 by decide,iteratedDeriv_succ,radiusIter3]
  exact funext fun t=>(radiusDeriv3 u t).deriv
private theorem radiusIter5 : iteratedDeriv 5 (fun t=>u.p t^2+u.q t^2)=radius5 u := by
  rw [show (5:ℕ)=4+1 by decide,iteratedDeriv_succ,radiusIter4]
  exact funext fun t=>(radiusDeriv4 u t).deriv
private theorem radiusIter6 : iteratedDeriv 6 (fun t=>u.p t^2+u.q t^2)=radius6 u := by
  rw [show (6:ℕ)=5+1 by decide,iteratedDeriv_succ,radiusIter5]
  exact funext fun t=>(radiusDeriv5 u t).deriv
private theorem radiusIter7 : iteratedDeriv 7 (fun t=>u.p t^2+u.q t^2)=radius7 u := by
  rw [show (7:ℕ)=6+1 by decide,iteratedDeriv_succ,radiusIter6]
  exact funext fun t=>(radiusDeriv6 u t).deriv
private def curvature0 (t : ℝ) : ℝ :=
  u.k t

private def curvature1 (t : ℝ) : ℝ :=
  u.v t

private def curvature2 (t : ℝ) : ℝ :=
  (-1 / 2 : ℝ) * u.k t^3 + (-1 : ℝ) * a * u.p t + (-1 : ℝ) * b * u.q t

private def curvature3 (t : ℝ) : ℝ :=
  (-3 / 2 : ℝ) * u.k t^2 * u.v t + (-1 : ℝ) * b * u.k t * u.p t + a * u.k t * u.q t + (-1 : ℝ) * b

private def curvature4 (t : ℝ) : ℝ :=
  (3 / 4 : ℝ) * u.k t^5 + (5 / 2 : ℝ) * a * u.k t^2 * u.p t + (5 / 2 : ℝ) * b * u.k t^2 * u.q t + (-3 : ℝ) * u.k t * u.v t^2 + a * u.k t + (-1 : ℝ) * b * u.v t * u.p t + a * u.v t * u.q t

private def curvature5 (t : ℝ) : ℝ :=
  (27 / 4 : ℝ) * u.k t^4 * u.v t + (3 : ℝ) * b * u.k t^3 * u.p t + (-3 : ℝ) * a * u.k t^3 * u.q t + (5 / 2 : ℝ) * b * u.k t^2 + (12 : ℝ) * a * u.k t * u.v t * u.p t + (12 : ℝ) * b * u.k t * u.v t * u.q t + (-3 : ℝ) * u.v t^3 + (2 : ℝ) * a * u.v t + a * b * u.p t^2 + (-1 : ℝ) * a^2 * u.p t * u.q t + b^2 * u.p t * u.q t + (-1 : ℝ) * a * b * u.q t^2

private theorem curvatureDeriv0 (t : ℝ) : HasDerivAt (curvature0 u) (curvature1 u t) t := by
  exact u.dk t

private theorem curvatureDeriv1 (t : ℝ) : HasDerivAt (curvature1 u) (curvature2 u t) t := by
  have h0 := (u.dv t)
  convert h0 using 1 <;> first | rfl | (dsimp [curvature1,curvature2]; ring)

private theorem curvatureDeriv2 (t : ℝ) : HasDerivAt (curvature2 u) (curvature3 u t) t := by
  have h0 := ((hasDerivAt_const t ((-1 / 2 : ℝ))).mul ((u.dk t).pow 3))
  have h1 := ((hasDerivAt_const t ((-1 : ℝ) * a)).mul (u.dp t))
  have h2 := ((hasDerivAt_const t ((-1 : ℝ) * b)).mul (u.dq t))
  convert ((h0.add h1).add h2) using 1 <;> first | rfl | (dsimp [curvature2,curvature3]; ring)

private theorem curvatureDeriv3 (t : ℝ) : HasDerivAt (curvature3 u) (curvature4 u t) t := by
  have h0 := (((hasDerivAt_const t ((-3 / 2 : ℝ))).mul ((u.dk t).pow 2)).mul (u.dv t))
  have h1 := (((hasDerivAt_const t ((-1 : ℝ) * b)).mul (u.dk t)).mul (u.dp t))
  have h2 := (((hasDerivAt_const t (a)).mul (u.dk t)).mul (u.dq t))
  have h3 := (hasDerivAt_const t ((-1 : ℝ) * b))
  convert (((h0.add h1).add h2).add h3) using 1 <;> first | rfl | (dsimp [curvature3,curvature4]; ring)

private theorem curvatureDeriv4 (t : ℝ) : HasDerivAt (curvature4 u) (curvature5 u t) t := by
  have h0 := ((hasDerivAt_const t ((3 / 4 : ℝ))).mul ((u.dk t).pow 5))
  have h1 := (((hasDerivAt_const t ((5 / 2 : ℝ) * a)).mul ((u.dk t).pow 2)).mul (u.dp t))
  have h2 := (((hasDerivAt_const t ((5 / 2 : ℝ) * b)).mul ((u.dk t).pow 2)).mul (u.dq t))
  have h3 := (((hasDerivAt_const t ((-3 : ℝ))).mul (u.dk t)).mul ((u.dv t).pow 2))
  have h4 := ((hasDerivAt_const t (a)).mul (u.dk t))
  have h5 := (((hasDerivAt_const t ((-1 : ℝ) * b)).mul (u.dv t)).mul (u.dp t))
  have h6 := (((hasDerivAt_const t (a)).mul (u.dv t)).mul (u.dq t))
  convert ((((((h0.add h1).add h2).add h3).add h4).add h5).add h6) using 1 <;> first | rfl | (dsimp [curvature4,curvature5]; ring)

private theorem curvatureIter0 : iteratedDeriv 0 u.k=curvature0 u := by funext t; simp [curvature0]
private theorem curvatureIter1 : iteratedDeriv 1 u.k=curvature1 u := by
  rw [show (1:ℕ)=0+1 by decide,iteratedDeriv_succ,curvatureIter0]
  exact funext fun t=>(curvatureDeriv0 u t).deriv
private theorem curvatureIter2 : iteratedDeriv 2 u.k=curvature2 u := by
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,curvatureIter1]
  exact funext fun t=>(curvatureDeriv1 u t).deriv
private theorem curvatureIter3 : iteratedDeriv 3 u.k=curvature3 u := by
  rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ,curvatureIter2]
  exact funext fun t=>(curvatureDeriv2 u t).deriv
private theorem curvatureIter4 : iteratedDeriv 4 u.k=curvature4 u := by
  rw [show (4:ℕ)=3+1 by decide,iteratedDeriv_succ,curvatureIter3]
  exact funext fun t=>(curvatureDeriv3 u t).deriv
private theorem curvatureIter5 : iteratedDeriv 5 u.k=curvature5 u := by
  rw [show (5:ℕ)=4+1 by decide,iteratedDeriv_succ,curvatureIter4]
  exact funext fun t=>(curvatureDeriv4 u t).deriv

theorem ordinary_radius_jets (t : ℝ) (hq : u.q t=0) :
    iteratedDeriv 2 (fun s=>u.p s^2+u.q s^2) t = 2*(1+u.k t*u.p t) ∧
    iteratedDeriv 3 (fun s=>u.p s^2+u.q s^2) t = 2*u.p t*u.v t := by
  refine ⟨?_ ,?_ ⟩
  · rw [radiusIter2]
    dsimp [radius2]
    ring
  · rw [radiusIter3]
    dsimp [radius3]
    simp only [hq]
    ring

theorem stationary_curvature_cubic (t : ℝ) (hq : u.q t=0) (hv : u.v t=0) :
    iteratedDeriv 3 u.k t = -b*(1+u.k t*u.p t) := by
  rw [curvatureIter3]
  dsimp [curvature3]
  simp only [hq,hv]
  ring

theorem flat_radius_and_curvature_jets (t : ℝ) (hq : u.q t=0) (hv : u.v t=0) (hm : 1+u.k t*u.p t=0) :
    iteratedDeriv 4 (fun s=>u.p s^2+u.q s^2) t = 2*u.p t*(-(u.k t)^3/2-a*u.p t) ∧
    iteratedDeriv 5 (fun s=>u.p s^2+u.q s^2) t = 0 ∧
    iteratedDeriv 7 (fun s=>u.p s^2+u.q s^2) t = -2*b*(u.p t)^2*(-(u.k t)^3/2-a*u.p t) ∧
    iteratedDeriv 2 u.k t = -(u.k t)^3/2-a*u.p t ∧
    iteratedDeriv 3 u.k t = 0 ∧
    iteratedDeriv 5 u.k t = -b*u.p t*(-(u.k t)^3/2-a*u.p t) := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · rw [radiusIter4]
    dsimp [radius4]
    simp only [hq,hv]
    linear_combination ((-2 : ℝ) * u.k t^2)*hm
  · rw [radiusIter5]
    dsimp [radius5]
    simp only [hq,hv]
    linear_combination ((-2 : ℝ) * b * u.p t)*hm
  · rw [radiusIter7]
    dsimp [radius7]
    simp only [hq,hv]
    linear_combination ((35 : ℝ) * b * u.k t^2 * u.p t + (28 : ℝ) * b * u.k t)*hm
  · rw [curvatureIter2]
    dsimp [curvature2]
    simp only [hq]
    ring
  · rw [curvatureIter3]
    dsimp [curvature3]
    simp only [hq,hv]
    linear_combination ((-1 : ℝ) * b)*hm
  · rw [curvatureIter5]
    dsimp [curvature5]
    simp only [hq,hv]
    linear_combination ((5 / 2 : ℝ) * b * u.k t^2)*hm

#print axioms flat_radius_and_curvature_jets
end ClosedSimilarity.RadialTurns
