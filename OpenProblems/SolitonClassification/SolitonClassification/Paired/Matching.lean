import SolitonClassification.Paired.Gauge

/-! # Endpoint cancellation and integral identities -/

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

def size := C.r-C.l
def out := ∫ s in C.l..C.r,C.k s*C.w s
def square := ∫ s in C.l..C.r,C.w s^2
def flux (s : ℝ) := C.w s*C.v s-C.k s^2/2*C.z s+β*C.k s

theorem sp : 0 < C.size := sub_pos.mpr C.lr
theorem onorm : C.out=C.size-(C.z C.r-C.z C.l) := by
  have g : Continuous (fun s => 1-C.k s*C.w s) := continuous_const.sub (C.ck.mul C.cw)
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=C.l) (b:=C.r) (fun s _ => C.dz s)
    (g.intervalIntegrable _ _)
  erw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((C.ck.mul C.cw).intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,mul_one] at i
  simp only [Pi.mul_apply] at i
  unfold out size
  linarith

theorem dflux (s : ℝ) : HasDerivAt C.flux (C.w s^2-C.k s^2/2) s := by
  apply ((((C.dw s).mul (C.dv s)).sub ((((C.dk s).pow 2).div_const 2).mul
    (C.dz s))).add ((C.dk s).const_mul β)).congr_deriv
  simp only [Pi.pow_apply]
  ring

theorem square_eq : C.square-C.bend/2=C.w C.r*C.v C.r-C.w C.l*C.v C.l := by
  have g : Continuous (fun s => C.w s^2-C.k s^2/2) :=
    (C.cw.pow 2).sub ((C.ck.pow 2).div_const 2)
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=C.l) (b:=C.r)
    (fun s _ => C.dflux s) (g.intervalIntegrable _ _)
  erw [intervalIntegral.integral_sub ((C.cw.pow 2).intervalIntegrable _ _)
    (((C.ck.pow 2).div_const 2).intervalIntegrable _ _),intervalIntegral.integral_div] at i
  simpa [flux,C.kr,C.kl,square,bend] using i

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

theorem left_gauge : C.gauge C.l =
    C.w C.l*(C.v C.l-amp a ω₀)-β*amp a ω₀*C.z C.l := by
  simp [gauge,Z,Λ,primitive,det,C.ul,ν,ξ,C.tl,C.xl,C.kl,F,V,J₁,amp]
  ring

theorem right_gauge : C.gauge C.r =
    C.w C.r*(C.v C.r+amp a ω₀)+β*amp a ω₀*C.z C.r := by
  simp [gauge,Z,Λ,primitive,det,C.ur,ν,ξ,C.tr,C.xr,C.kr,F,V,J₁,amp]
  ring

theorem vnn : 0 ≤ C.vol := intervalIntegral.integral_nonneg C.lr.le (fun _ _ => sq_nonneg _)

theorem height {s : ℝ} (hs : s ∈ Ioo C.l C.r) : C.t s^2=sin (C.x s) :=
  hgt_sq (Ioo_subset_Icc_self (C.xi hs))

theorem turn_integral : (∫ s in C.l..C.r,C.k s)=ω₀*π := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => C.dθ s)
    (C.ck.intervalIntegrable _ _),C.left,C.right,sub_zero]

theorem hgt_integral : (∫ s in C.l..C.r,C.k s*sin (C.x s))=2*ω₀ := by
  have d (s : ℝ) : HasDerivAt (fun t => -ω₀*cos (C.x t)) (C.k s*sin (C.x s)) s := by
    apply (((C.dx s).cos).const_mul (-ω₀)).congr_deriv
    have w := C.band.pos
    field_simp
  have f := C.ck
  have g := C.cx
  have c : Continuous (fun s => C.k s*sin (C.x s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
    (c.intervalIntegrable _ _),C.xl,C.xr,cos_zero,cos_pi]
  ring

theorem height_total : (∫ s in C.l..C.r,C.k s*C.t s^2) = 2*ω₀ := by
  rw [←C.hgt_integral]
  apply intervalIntegral.integral_congr_uIoo
  intro s hs
  rw [uIoo_of_lt C.lr] at hs
  simp only [C.height hs]

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

/-- Matching of physical boundary data with one parameter reversed.
No exchange symmetry between the interiors is required. -/
structure Joined {a ω₀ β : ℝ} (C Y : Leaf a ω₀ β) : Prop where
  vl : C.v C.l=Y.v Y.l
  vr : C.v C.r=Y.v Y.r
  wl : C.w C.l+Y.w Y.l=0
  wr : C.w C.r+Y.w Y.r=0
  zl : C.z C.l+Y.z Y.l=0
  zr : C.z C.r+Y.z Y.r=0

namespace Joined
variable {a ω₀ β : ℝ} {C Y : Leaf a ω₀ β} (J : Joined C Y)
include J

theorem swap : Joined Y C :=
  ⟨J.vl.symm,J.vr.symm,add_comm _ _ |>.trans J.wl,add_comm _ _ |>.trans J.wr,
    add_comm _ _ |>.trans J.zl,add_comm _ _ |>.trans J.zr⟩

theorem total_out : C.out+Y.out=C.size+Y.size := by
  rw [C.onorm,Y.onorm]
  linarith only [J.zl,J.zr]

theorem total_square : C.square+Y.square=(C.bend+Y.bend)/2 := by
  have i := C.square_eq
  rw [J.vl,J.vr] at i
  linarith only [i,Y.square_eq,congrArg (fun x => x*Y.v Y.l) J.wl,
    congrArg (fun x => x*Y.v Y.r) J.wr]

theorem total_gauge : C.gauge C.r-C.gauge C.l+(Y.gauge Y.r-Y.gauge Y.l)=0 := by
  rw [C.right_gauge,C.left_gauge,Y.right_gauge,Y.left_gauge,J.vl,J.vr,
    eq_neg_of_add_eq_zero_left J.wl,eq_neg_of_add_eq_zero_left J.wr,
    eq_neg_of_add_eq_zero_left J.zl,eq_neg_of_add_eq_zero_left J.zr]
  ring

end Joined

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

theorem join_Cauchy {x y p q u v : ℝ} (i : x^2 ≤ p*q) (j : y^2 ≤ u*v)
    (a : 0 ≤ p) (b : 0 ≤ q) (c : 0 ≤ u) (d : 0 ≤ v) :
    (x+y)^2 ≤ (p+u)*(q+v) := by
  have h : (2*x*y)^2 ≤ (p*v+u*q)^2 := by
    linarith only [mul_le_mul i j (sq_nonneg y) (mul_nonneg a b),sq_nonneg (p*v-u*q)]
  have e : 2*x*y ≤ p*v+u*q := by
    nlinarith only [h,add_nonneg (mul_nonneg a d) (mul_nonneg c b)]
  linarith

theorem positive_inside {l r : ℝ} {f : ℝ → ℝ}
    (h : l < r) (c : Continuous f) (p : ∀ s ∈ Ioo l r,0 < f s) :
    0 < ∫ s in l..r,f s := by
  let P (s : ℝ) := ∫ t in l..s,f t
  have d (s : ℝ) : HasDerivAt P (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have m : StrictMonoOn P (Icc l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s _ => (d s).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro s hs
    rw [(d s).deriv]
    exact p s hs
  simpa [P] using m (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h

namespace Leaf
variable {a ω₀ β : ℝ} (C : Leaf a ω₀ β)

theorem vp : 0 < C.vol :=
  positive_inside C.lr (C.ct.pow 2) (fun _ hs => sq_pos_of_pos (hgt_pos (C.xi hs)))

theorem bright_nn : 0 ≤ C.bright :=
  intervalIntegral.integral_nonneg C.lr.le (fun _ _ => sq_nonneg _)

theorem square_nn : 0 ≤ C.square :=
  intervalIntegral.integral_nonneg C.lr.le (fun _ _ => sq_nonneg _)

theorem cs_out : C.out^2 ≤ C.bend*C.square :=
  LowBending.interval_integral_mul_sq_le C.ck C.cw C.lr.le

theorem cs_height : (2*ω₀)^2 ≤ C.size*C.bright := by
  have i := LowBending.interval_integral_mul_sq_le (continuous_const (y:=(1:ℝ)))
    (C.ck.mul (C.ct.pow 2)) C.lr.le
  simp only [Pi.mul_apply,Pi.pow_apply,one_mul,one_pow,
    intervalIntegral.integral_const,smul_eq_mul,mul_one,C.height_total] at i
  exact i

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Joined
variable {a ω₀ β : ℝ} {C Y : Leaf a ω₀ β} (J : Joined C Y)
include J

theorem square_ratio : 2*(C.size+Y.size)^2 ≤ (C.bend+Y.bend)^2 := by
  have i := join_Cauchy C.cs_out Y.cs_out C.bn C.square_nn Y.bn Y.square_nn
  rw [J.total_out,J.total_square] at i
  linarith

theorem bp : 0 < C.bend+Y.bend := by
  nlinarith only [J.square_ratio,add_nonneg C.bn Y.bn,sq_pos_of_pos (add_pos C.sp Y.sp)]

variable (u : (C.size+Y.size)*(C.bend+Y.bend) ≤ 36*π)
include u

theorem size_le : C.size+Y.size ≤ 9 :=
  length_cap (add_pos C.sp Y.sp) u J.square_ratio J.bp.le

omit J in
theorem bright_le : 0.25*(C.bend+Y.bend) ≤ C.bright+Y.bright := by
  apply moment_floor C.band (add_pos C.sp Y.sp) u
  have i := join_Cauchy C.cs_height Y.cs_height C.sp.le C.bright_nn Y.sp.le Y.bright_nn
  linarith only [i]

theorem M_le : (C.M+Y.M)^2*(C.bend+Y.bend) ≤ 164*(C.cost+Y.cost) := by
  have i : C.M^2 ≤ ((6/5)^2*C.size)*C.cost := C.msq
  have j : Y.M^2 ≤ ((6/5)^2*Y.size)*Y.cost := Y.msq
  have h := join_Cauchy i j (mul_nonneg (sq_nonneg _) C.sp.le) C.cn
    (mul_nonneg (sq_nonneg _) Y.sp.le) Y.cn
  have r : (6/5)^2*((C.size+Y.size)*(C.bend+Y.bend)) ≤ 164 := by linarith [pi_lt_d2]
  linarith only [mul_le_mul_of_nonneg_right h J.bp.le,
    mul_le_mul_of_nonneg_right r (add_nonneg C.cn Y.cn)]

end Joined

end ClosedSimilarity.Paired

#print axioms ClosedSimilarity.Paired.Leaf.onorm
#print axioms ClosedSimilarity.Paired.Leaf.dflux
#print axioms ClosedSimilarity.Paired.Leaf.square_eq
#print axioms ClosedSimilarity.Paired.Leaf.left_gauge
#print axioms ClosedSimilarity.Paired.Leaf.right_gauge
#print axioms ClosedSimilarity.Paired.Leaf.height
#print axioms ClosedSimilarity.Paired.Leaf.height_total
#print axioms ClosedSimilarity.Paired.Joined.swap
#print axioms ClosedSimilarity.Paired.Joined.total_out
#print axioms ClosedSimilarity.Paired.Joined.total_square
#print axioms ClosedSimilarity.Paired.Joined.total_gauge
#print axioms ClosedSimilarity.Paired.join_Cauchy
#print axioms ClosedSimilarity.Paired.positive_inside
#print axioms ClosedSimilarity.Paired.Leaf.vp
#print axioms ClosedSimilarity.Paired.Leaf.cs_out
#print axioms ClosedSimilarity.Paired.Leaf.cs_height
#print axioms ClosedSimilarity.Paired.Joined.square_ratio
#print axioms ClosedSimilarity.Paired.Joined.bp
#print axioms ClosedSimilarity.Paired.Joined.size_le
#print axioms ClosedSimilarity.Paired.Joined.bright_le
#print axioms ClosedSimilarity.Paired.Joined.M_le
