import SolitonClassification.Paired.Matching

/-! # Testing the force against the sine height -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Endpoint
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

def weighted := ∫ s in C.l..C.r,C.w s*C.t s^2
def cube := ∫ s in C.l..C.r,C.k s^3*C.t s^2
def moment (s : ℝ) := C.v s*sin (C.x s)-C.k s^2/(2*ω₀)*cos (C.x s)

theorem dmoment (s : ℝ) : HasDerivAt C.moment
    (C.w s*sin (C.x s)-d a/2*(C.k s^3*sin (C.x s))) s := by
  apply (((C.dv s).mul (C.dx s).sin).sub ((((C.dk s).pow 2).div_const
    (2*ω₀)).mul (C.dx s).cos)).congr_deriv
  have i : d a*ω₀^2=ω₀^2-1 := by linarith [C.band.DX,C.band.eq]
  have j := C.band.pos
  simp only [Pi.pow_apply]
  field_simp
  norm_num
  linarith only [congrArg (fun x => x*C.k s^3*sin (C.x s)) i]

theorem weighted_eq : C.weighted=d a/2*C.cube := by
  have u : Continuous (fun s => C.w s*C.t s^2) := C.cw.mul (C.ct.pow 2)
  have v : Continuous (fun s => d a/2*(C.k s^3*C.t s^2)) :=
    continuous_const.mul ((C.ck.pow 3).mul (C.ct.pow 2))
  have w : Continuous (fun s => C.w s*sin (C.x s)-d a/2*(C.k s^3*sin (C.x s))) :=
    (C.cw.mul (Real.continuous_sin.comp C.cx)).sub (continuous_const.mul ((C.ck.pow 3).mul (Real.continuous_sin.comp C.cx)))
  rw [←sub_eq_zero,weighted,cube,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub (u.intervalIntegrable _ _) (v.intervalIntegrable _ _)]
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=C.l) (b:=C.r)
    (fun s _ => C.dmoment s) (w.intervalIntegrable _ _)
  simp only [moment,C.xl,C.xr,C.kl,C.kr,sin_zero,sin_pi] at i
  norm_num at i
  apply Eq.trans _ i
  apply intervalIntegral.integral_congr_uIoo
  intro s hs
  rw [uIoo_of_lt C.lr] at hs
  simp only [C.height hs]

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

theorem wcs : C.weighted^2 ≤ C.square*C.vol := by
  have i : C.weighted^2 ≤ C.square*(∫ s in C.l..C.r,(C.t s^2)^2) :=
    LowBending.interval_integral_mul_sq_le C.cw (C.ct.pow 2) C.lr.le
  apply i.trans (mul_le_mul_of_nonneg_left _ C.square_nn)
  apply intervalIntegral.integral_mono_on_of_le_Ioo C.lr.le
    (((C.ct.pow 2).pow 2).intervalIntegrable _ _) ((C.ct.pow 2).intervalIntegrable _ _)
  intro s hs
  change (C.t s^2)^2 ≤ C.t s^2
  have u : C.t s^2 ≤ 1 := by rw [C.height hs];exact sin_le_one _
  nlinarith [sq_nonneg (C.t s)]

theorem tangent (z : ℝ) (p : 0 ≤ z) :
    (3*z^2)*(2*ω₀)-(2*z^3)*C.vol ≤ C.cube := by
  have i : Continuous (fun s => 3*z^2*(C.k s*C.t s^2)) :=
    continuous_const.mul (C.ck.mul (C.ct.pow 2))
  have j : Continuous (fun s => 2*z^3*C.t s^2) := continuous_const.mul (C.ct.pow 2)
  rw [←C.height_total,vol,cube,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_const_mul (2*z^3),
    ←intervalIntegral.integral_sub (i.intervalIntegrable _ _) (j.intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on C.lr.le ((i.sub j).intervalIntegrable _ _)
    (((C.ck.pow 3).mul (C.ct.pow 2)).intervalIntegrable _ _)
  intro s hs
  change 3*z^2*(C.k s*C.t s^2)-2*z^3*C.t s^2 ≤ C.k s^3*C.t s^2
  have h := C.knn hs
  linarith only [mul_nonneg (show 0 ≤ C.k s+2*z by positivity)
    (sq_nonneg ((C.k s-z)*C.t s))]

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Joined
variable {a ω₀ β : ℝ} {C Y : Leaf a ω₀ β} (J : Joined C Y)
include J

omit J in
theorem cubic (C Y : Leaf a ω₀ β) :
    (4*ω₀)^3 ≤ (C.vol+Y.vol)^2*(C.cube+Y.cube) := by
  let z := (4*ω₀)/(C.vol+Y.vol)
  have p := add_pos C.vp Y.vp
  have v : 0 ≤ z := (div_pos (mul_pos (by norm_num) C.band.pos) p).le
  have e : z*(C.vol+Y.vol)=4*ω₀ := div_mul_cancel₀ _ p.ne'
  have i : (3*z^2)*(4*ω₀)-(2*z^3)*(C.vol+Y.vol) ≤ C.cube+Y.cube := by
    linarith only [C.tangent z v,Y.tangent z v]
  apply le_trans _ (mul_le_mul_of_nonneg_left i (sq_nonneg _))
  rw [←e]
  exact le_of_eq (by ring)

theorem force : 2048*d a^2*ω₀^6 ≤ (C.bend+Y.bend)*(C.vol+Y.vol)^5 := by
  have h := join_Cauchy C.wcs Y.wcs C.square_nn C.vnn Y.square_nn Y.vnn
  rw [J.total_square] at h
  apply force_moment C.band (add_pos C.vp Y.vp) (cubic C Y) h
  rw [C.weighted_eq,Y.weighted_eq,mul_add]

end Joined

end ClosedSimilarity.Paired

#print axioms ClosedSimilarity.Paired.Leaf.dmoment
#print axioms ClosedSimilarity.Paired.Leaf.weighted_eq
#print axioms ClosedSimilarity.Paired.Leaf.wcs
#print axioms ClosedSimilarity.Paired.Leaf.tangent
#print axioms ClosedSimilarity.Paired.Joined.cubic
#print axioms ClosedSimilarity.Paired.Joined.force
