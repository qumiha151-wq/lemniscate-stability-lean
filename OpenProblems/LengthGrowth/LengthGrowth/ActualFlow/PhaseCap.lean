import LengthGrowth.ActualFlow.PhaseEllipse

noncomputable section
open Set
namespace LengthGrowth.PhaseLimit

def cap (k u : ℝ) := Real.sqrt u / (1+k*Real.sqrt u)
def slope (k u : ℝ) := 1/(2*Real.sqrt u*(1+k*Real.sqrt u)^2)
def second (k u : ℝ) :=
  -(1+3*k*Real.sqrt u)/(4*(Real.sqrt u)^3*(1+k*Real.sqrt u)^3)
def splitCost (k u : ℝ) := cap k u + Real.sqrt u / (2*(1+k*Real.sqrt u)^2)

theorem cap_continuous {k : ℝ} (hk : 0 ≤ k) : Continuous (cap k) :=
  Real.continuous_sqrt.div (continuous_const.add
    (continuous_const.mul Real.continuous_sqrt)) (fun x => by dsimp; positivity)

theorem cost_continuous {k : ℝ} (hk : 0 ≤ k) : Continuous (splitCost k) :=
  (cap_continuous hk).add (Real.continuous_sqrt.div
    (continuous_const.mul ((continuous_const.add
      (continuous_const.mul Real.continuous_sqrt)).pow 2)) (fun x => by dsimp; positivity))

theorem cap_derivatives {k u : ℝ} (hk : 0 ≤ k) (hu : 0 < u) :
    HasDerivAt (cap k) (slope k u) u ∧ HasDerivAt (slope k) (second k u) u := by
  have r := Real.sqrt_pos.mpr hu
  have dr := Real.hasDerivAt_sqrt hu.ne'
  have db := (dr.const_mul k).const_add 1
  constructor
  · apply (dr.div db (by positivity)).congr_deriv
    unfold slope
    field_simp
    ring
  · apply ((hasDerivAt_const u (1:ℝ)).div
      ((dr.const_mul 2).mul (db.pow 2)) (by exact ne_of_gt (show (0:ℝ) < 2 * Real.sqrt u * (1 + k * Real.sqrt u)^2 by positivity))).congr_deriv
    unfold second
    norm_num
    field_simp
    ring

/-- The two quadratic coefficients are exactly negative squares times
nonnegative factors, uniformly through the limit of a vanishing cap parameter. -/
theorem cap_coefficients {k u : ℝ} (hk : 0 ≤ k) (hu : 0 < u) :
    u*slope k u - cap k u - 2*u^2*second k u = -k^2*(cap k u)^3 ∧
    2*u*slope k u - cap k u = -k*(cap k u)^2 := by
  have r := Real.sqrt_pos.mpr hu
  have sq := Real.sq_sqrt hu.le
  unfold slope cap second
  generalize he : Real.sqrt u = x at *
  rw [←sq]
  constructor <;> field_simp <;> ring

theorem cap_dissipation {k u : ℝ} (hk : 0 ≤ k) (hu : 0 < u)
    (r a D : ℝ) (proj : 3/2*r^2+3*a^2 ≤ D) :
    (u*slope k u - cap k u)*D +
      3*(-u^2*second k u*r^2 + u*slope k u*a^2) ≤
    -(3/2*k^2*(cap k u)^3*r^2+3*k*(cap k u)^2*a^2) := by
  obtain ⟨rad,ang⟩ := cap_coefficients hk hu
  have s0 : 0 ≤ slope k u := by unfold slope; positivity
  have c0 : 0 ≤ cap k u := by unfold cap; positivity
  have m : u*slope k u-cap k u ≤ 0 := by
    linarith only [ang,mul_nonneg hu.le s0,mul_nonneg hk (sq_nonneg (cap k u))]
  linarith only [mul_le_mul_of_nonpos_left proj m,
    congrArg (fun q => q*r^2) rad, congrArg (fun q => q*a^2) ang]

theorem cost_mono {k : ℝ} (hk : 0 ≤ k) : Monotone (splitCost k) := by
  intro u v huv
  let x := Real.sqrt u
  let y := Real.sqrt v
  have xp : 0 ≤ x := Real.sqrt_nonneg _
  have yp : 0 ≤ y := Real.sqrt_nonneg _
  have xy : x ≤ y := Real.sqrt_le_sqrt huv
  change x/(1+k*x)+x/(2*(1+k*x)^2) ≤ y/(1+k*y)+y/(2*(1+k*y)^2)
  field_simp
  have pos : 0 ≤ (y-x)*(3+2*k*(x+y)+k^2*x*y) :=
    mul_nonneg (sub_nonneg.mpr xy) (by positivity)
  linarith only [pos]

theorem cost_subadd {k u v : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    splitCost k (u+v) ≤ splitCost k u + splitCost k v := by
  let c (x : ℝ) := 1/(1+k*Real.sqrt x) + 1/(2*(1+k*Real.sqrt x)^2)
  have eq (x : ℝ) : splitCost k x = Real.sqrt x*c x := by
    unfold splitCost cap c
    ring
  have dec : Antitone c := by
    intro x y h
    have a := add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hk) 1
    apply add_le_add
    · exact one_div_le_one_div_of_le (by positivity) a
    · exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) a 2) (by norm_num))
  have sub : Real.sqrt (u+v) ≤ Real.sqrt u + Real.sqrt v := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [Real.sq_sqrt hu,Real.sq_sqrt hv,
      mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]
  rw [eq,eq,eq]
  calc
    _ ≤ (Real.sqrt u+Real.sqrt v)*c (u+v) :=
      mul_le_mul_of_nonneg_right sub (by unfold c; positivity)
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (dec (le_add_of_nonneg_right hv)) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left (dec (le_add_of_nonneg_left hu)) (Real.sqrt_nonneg _))

end LengthGrowth.PhaseLimit
#print axioms LengthGrowth.PhaseLimit.cap_dissipation
