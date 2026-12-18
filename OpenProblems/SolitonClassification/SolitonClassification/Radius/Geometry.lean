import SolitonClassification.Radius.Reverse

/-! # Two-sided comparison from the physical similarity center, including the round case. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.Pitch
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

variable {Y U : ℝ}

def upper : ℝ := 780*(1+(10^128)^2)
def lower : ℝ := constants.d^3/16

theorem upper_large : 1 ≤ upper := by unfold upper;norm_num
theorem lower_pos : 0 < lower := div_pos (pow_pos constants.dp 3) (by norm_num)
theorem lower_small : lower ≤ 1 := by
  unfold lower
  have i : constants.d^3 ≤ 1 := pow_le_one₀ constants.dp.le constants.one
  linarith

theorem scaled_comparison (nn : 0 < a) (q : 0 ≤ Y) (v : 0 ≤ U)
    (i : |b| ≤ 10^128*a) (l : a*U ≤ 780*((a^2+b^2)*Y))
    (r : constants.d^3*((a^2+b^2)*Y) ≤ 8*(a+|b|)*U) :
    lower*a*Y ≤ U ∧ U ≤ upper*a*Y := by
  have p : 0 < a^2+b^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos nn) (sq_nonneg _)
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<16) p)
    have m : a*(a+|b|) ≤ 2*(a^2+b^2) := by
      nlinarith [sq_nonneg (a-|b|),sq_abs b,sq_nonneg b]
    unfold lower
    linarith only [mul_le_mul_of_nonneg_left r nn.le,mul_le_mul_of_nonneg_right m v]
  apply le_of_mul_le_mul_left _ nn
  have y := pow_le_pow_left₀ (abs_nonneg _) i 2
  rw [sq_abs,mul_pow] at y
  unfold upper
  linarith only [l,mul_le_mul_of_nonneg_right y q]

def radial {L} (z : PeriodicSupportProfile a b L) (s) := z.p s^2+z.q s^2
def magnitude {L} (z : PeriodicSupportProfile a b L) (s) :=
  Real.sqrt ((z.k s^2/2)^2+z.v s^2)

theorem factor {L} (z : PeriodicSupportProfile a b L) (l : 0 < L)
    (n : ¬∃ K, ∀ s,z.k s=K) (s) :
    (ofSupport z l n).R s = (a^2+b^2)*radial z s := by
  simp only [ofSupport,Orbit.R,PeriodicSupportProfile.force,radial]
  ring

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

variable {L : ℝ}

def Equivalent (a : ℝ) (r s : ℝ → ℝ) :=
  ∃ x t, (∀ u, r u ≤ r x) ∧ (∀ u, s u ≤ s t) ∧
    lower*a*r x ≤ s t ∧ s t ≤ upper*a*r x

theorem varying (y : PeriodicSupportProfile a b L) (p : 0 < L)
    (n : ¬∃ K, ∀ s,y.k s=K) :
    Equivalent a (radial y) (magnitude y) := by
  let z := ofSupport y p n
  have nn := y.dilation_pos p
  obtain ⟨x,r⟩ := load_peak z
  obtain ⟨t,k⟩ := peak (size_cont z) (show Function.Periodic (size z) z.period from
    fun s => by rw [size,size,z.periodic_S]) z.pos
  have i (s) : z.R s = (a^2+b^2)*radial y s := factor y p n s
  have j (s) : radial y s ≤ radial y x := by
    have g := r s
    rw [i,i] at g
    exact le_of_mul_le_mul_left g (add_pos_of_pos_of_nonneg (sq_pos_of_pos nn) (sq_nonneg _))
  obtain ⟨u,v⟩ := comparable nn r k
  rw [i] at u v
  have g : 0 ≤ radial y x := by unfold radial;positivity
  exact ⟨x,t,j,k,scaled_comparison nn g (size_nn z t) (z.pitch nn.le) u v⟩

theorem stationary (y : PeriodicSupportProfile a b L) {K : ℝ} (nz : K ≠ 0) (e : K^4=2*a) (d : ∀ u, y.k u = K)
    (v : ∀ u, y.v u = 0) (p : ∀ u, y.p u=-1/K) (q : ∀ u,y.q u=0) :
    Equivalent a (radial y) (magnitude y) := by
  have r (s) : radial y s = (-1/K)^2 := by simp [radial,p,q]
  have w (s) : magnitude y s = K^2/2 := by
    simp only [magnitude,d,v,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
    exact Real.sqrt_sq (by positivity)
  have l : a*((-1/K)^2) = K^2/2 := by
    field_simp
    linarith
  refine ⟨0,0,fun s => by rw [r,r],fun s => by rw [w,w],?_⟩
  rw [w,r,mul_assoc,l,mul_assoc,l]
  have j : 0 ≤ K^2/2 := by positivity
  exact ⟨mul_le_of_le_one_left j lower_small,le_mul_of_one_le_left j upper_large⟩

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

/-- Peak stress and dilation times the peak square radius are comparable.
No bound on the support period is needed. -/
theorem support_bounds {L : ℝ} (y : PeriodicSupportProfile a b L) (l : 0 < L) :
    Equivalent a (radial y) (magnitude y) := by
  rcases Threshold.dichotomy y l with ⟨K,h,d,c,v,e,r⟩|⟨⟨s,_,hi⟩,⟨t,_,hj⟩,_⟩
  · exact stationary y h d c v e r
  apply varying y l
  rintro ⟨K,m⟩
  rw [m] at hi hj
  linarith [(Threshold.rms y l).1]

open ClosedUnitFrenetCurve
def squareRadius (c : ClosedUnitFrenetCurve) (x y t : ℝ) :=
  (c.x t-x)^2+(c.y t-y)^2
def stress (c : ClosedUnitFrenetCurve) (t : ℝ) :=
  Real.sqrt ((c.k t^2/2)^2+c.v t^2)

theorem centered (c : ClosedUnitFrenetCurve)
    (u : ∀ s, c.positionForce s = -a*c.normalSupport s -b*c.tangentSupport s) :
    Equivalent a (squareRadius c 0 0) (stress c) := by
  have e : squareRadius c 0 0 = radial (c.centeredSupportProfile u) := by
    funext s
    simp only [squareRadius,sub_zero,radial,centeredSupportProfile,normalSupport,tangentSupport]
    linear_combination -(c.x s^2+c.y s^2)*c.unit s
  rw [e]
  exact support_bounds _ c.period_pos

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

open ClosedUnitFrenetCurve
def centerX (a b vx vy : ℝ) := (-a*vx-b*vy)/(a^2+b^2)
def centerY (a b vx vy : ℝ) := (b*vx-a*vy)/(a^2+b^2)

theorem geometric (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀ s,c.positionForce s = -a*c.normalSupport s - b*c.tangentSupport s +
      vx*c.ty s - vy*c.tx s) :
    0 < a ∧ Equivalent a
      (squareRadius c (centerX a b vx vy) (centerY a b vx vy)) (stress c) := by
  have nn := (universal_pitch c a b vx vy law).1
  have q : a^2+b^2 ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos nn) (sq_nonneg b)).ne'
  let X := centerX a b vx vy
  let Y := centerY a b vx vy
  let g := c.lowBendingRecenter X Y
  have h (s) : g.positionForce s = -a*g.normalSupport s-b*g.tangentSupport s := by
    rw [g.positionForce_eq]
    change c.force s = _
    rw [←c.positionForce_eq,law]
    simp only [g,X,Y,centerX,centerY,lowBendingRecenter,normalSupport,tangentSupport]
    field_simp [q]
    ring
  have e : squareRadius g 0 0 = squareRadius c X Y := by
    funext s; simp [squareRadius,g,lowBendingRecenter]
  have i := centered g h
  rw [e] at i
  exact ⟨nn,i⟩

end ClosedSimilarity.Radius

#print axioms ClosedSimilarity.Radius.scaled_comparison
#print axioms ClosedSimilarity.Radius.varying
#print axioms ClosedSimilarity.Radius.stationary
#print axioms ClosedSimilarity.Radius.support_bounds
#print axioms ClosedSimilarity.Radius.centered
#print axioms ClosedSimilarity.Radius.geometric
