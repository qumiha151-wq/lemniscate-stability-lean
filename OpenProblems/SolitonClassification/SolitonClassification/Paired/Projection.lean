import SolitonClassification.Paired.Moments

/-! # A position coordinate and the first bound -/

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

def mid (s : ℝ) := C.θ s-ω₀*π/2
def testCos (s : ℝ) := cos (C.mid s)
def coord (s : ℝ) := ((C.z s-β*C.w s)*C.testCos s+(C.w s+β*C.z s)*sin (C.mid s))/(1+β^2)
def referencePoint (s : ℝ) := G a ω₀ (C.t s) (cos (C.x s))*C.testCos s+
  F a (C.t s)*sin (C.mid s)
def diff (s : ℝ) := C.coord s-C.referencePoint s
def g (s : ℝ) := 2*edgeCos ω₀+(1-edgeCos ω₀)*C.testCos s
def mean := ∫ s in C.l..C.r,C.testCos s
def weightInt := ∫ s in C.l..C.r,C.g s

theorem cmid : Continuous C.mid := C.cθ.sub continuous_const
theorem dmid (s : ℝ) : HasDerivAt C.mid (C.k s) s := (C.dθ s).sub_const _
theorem ctestCos : Continuous C.testCos := by
  have m := C.cmid; unfold testCos; fun_prop
theorem cg : Continuous C.g := continuous_const.add (continuous_const.mul C.ctestCos)

theorem mid_bound (hs : s ∈ Ioo C.l C.r) : -edgeCos ω₀ ≤ C.testCos s := by
  rw [edgeCos,neg_neg,testCos,←cos_abs (C.mid s)]
  have i : |C.mid s| ≤ ω₀*π/2 := by
    rw [abs_le,mid]
    constructor <;> linarith [(C.θi s hs).1,(C.θi s hs).2]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith [mul_le_mul_of_nonneg_right C.band.ω₀_range.2 pi_pos.le,pi_pos]) i

theorem weight (hs : s ∈ Ioo C.l C.r) : (1+edgeCos ω₀)* |C.testCos s| ≤
    2*edgeCos ω₀+(1-edgeCos ω₀)*C.testCos s :=
  majorant (by linarith [C.band.edge_pos]) (C.mid_bound hs) (cos_le_one _)

theorem gnn (hs : s ∈ Ioo C.l C.r) : 0 ≤ C.g s :=
  (mul_nonneg (by linarith [C.band.edge_pos] : 0 ≤ 1+edgeCos ω₀)
    (abs_nonneg _)).trans (C.weight hs)

theorem dcoord (s : ℝ) : HasDerivAt C.coord (C.testCos s) s := by
  have i := (C.dz s).sub ((C.dw s).const_mul β)
  have j := (C.dw s).add ((C.dz s).const_mul β)
  apply (((i.mul (C.dmid s).cos).add (j.mul (C.dmid s).sin)).div_const (1+β^2)).congr_deriv
  unfold testCos
  simp only [Pi.add_apply,Pi.sub_apply]
  field_simp
  ring

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

theorem ccoord : Continuous C.coord := continuous_iff_continuousAt.mpr fun s => (C.dcoord s).continuousAt

theorem cdiff : Continuous C.diff := by
  apply C.ccoord.sub
  have q := C.ctestCos
  have f := C.ct
  have i := C.cx
  have g := C.cmid
  unfold referencePoint G F P J₂ L
  fun_prop

theorem ddiff (hs : s ∈ Ioo C.l C.r) :
    HasDerivAt C.diff (C.error s*C.testCos s) s := by
  have d := C.band.derG (C.xi hs) (C.dx s)
  have h := C.band.derF (C.xi hs) (C.dx s)
  apply ((C.dcoord s).sub ((d.mul (C.dmid s).cos).add (h.mul (C.dmid s).sin))).congr_deriv
  unfold error f t testCos
  ring

theorem mean_eq : C.mean=C.coord C.r-C.coord C.l :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => C.dcoord s)
    (C.ctestCos.intervalIntegrable _ _)

theorem weight_value : C.weightInt=2*edgeCos ω₀*C.size+(1-edgeCos ω₀)*C.mean := by
  have i : Continuous (fun _ : ℝ => 2*edgeCos ω₀) := continuous_const
  have j : Continuous (fun s => (1-edgeCos ω₀)*C.testCos s) := continuous_const.mul C.ctestCos
  unfold weightInt g size mean
  rw [intervalIntegral.integral_add (i.intervalIntegrable _ _) (j.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul (1-edgeCos ω₀),intervalIntegral.integral_const,smul_eq_mul]
  ring

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

theorem vol_bound : C.vol ≤ 0.24*ω₀^2*C.size+0.6*C.mean := by
  have g : Continuous (fun _ : ℝ => 0.24*ω₀^2) := continuous_const
  have h : Continuous (fun s => 0.6*C.testCos s) := continuous_const.mul C.ctestCos
  have i : (∫ _ in C.l..C.r,0.24*ω₀^2)=0.24*ω₀^2*C.size := by
    rw [intervalIntegral.integral_const,smul_eq_mul,size,mul_comm]
  rw [←i,mean,←intervalIntegral.integral_const_mul 0.6,
    ←intervalIntegral.integral_add (g.intervalIntegrable _ _) (h.intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on_of_le_Ioo C.lr.le
    ((C.ct.pow 2).intervalIntegrable _ _) ((g.add h).intervalIntegrable _ _)
  intro s hs
  have v := sine_majorant C.band (Ioo_subset_Icc_self (C.xi hs))
  have z : ω₀*C.x s=C.θ s := by rw [x,mul_div_cancel₀ _ C.band.pos.ne']
  rw [z] at v
  change C.t s^2 ≤ _
  rw [C.height hs]
  exact v

theorem mid_l : C.mid C.l= -(ω₀*π/2) := by rw [mid,C.left,zero_sub]
theorem mid_r : C.mid C.r= ω₀*π/2 := by rw [mid,C.right];ring

theorem diff_jump : C.diff C.r-C.diff C.l=C.mean-2*edgeCos ω₀*a*slope a ω₀ := by
  rw [C.mean_eq,diff,diff,referencePoint,referencePoint,testCos,testCos,C.mid_l,C.mid_r,
    C.tl,C.tr,C.xl,C.xr,cos_pi,cos_zero,cos_neg,edgeCos]
  unfold G J₂ F Endpoint.slope
  ring

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Joined
variable {a ω₀ β : ℝ} {C Y : Leaf a ω₀ β} (J : Joined C Y)
include J

theorem total_mean : C.mean+Y.mean=0 := by
  rw [C.mean_eq,Y.mean_eq]
  unfold Leaf.coord Leaf.testCos
  rw [C.mid_l,C.mid_r,Y.mid_l,Y.mid_r,eq_neg_of_add_eq_zero_left J.wl,
    eq_neg_of_add_eq_zero_left J.wr,eq_neg_of_add_eq_zero_left J.zl,eq_neg_of_add_eq_zero_left J.zr]
  ring

theorem total_weight : C.weightInt+Y.weightInt=2*edgeCos ω₀*(C.size+Y.size) := by
  rw [C.weight_value,Y.weight_value,eq_neg_of_add_eq_zero_left J.total_mean]
  ring

theorem total_vol : C.vol+Y.vol ≤ 0.24*ω₀^2*(C.size+Y.size) := by
  linarith only [C.vol_bound,Y.vol_bound,J.total_mean]

theorem pay_rough (u : (C.size+Y.size)*(C.bend+Y.bend) ≤ 36*π) :
    0 ≤ mass a ω₀*(C.vol+Y.vol)-
      ((1.03*(C.bend+Y.bend)-0.36*(C.bright+Y.bright))*mix a ω₀^2+
        0.041*(C.vol+Y.vol))/3 := by
  have d := compression C.band J.bp (add_pos C.vp Y.vp) u J.total_vol J.force
  linarith only [first_total C.band (add_nonneg C.vnn Y.vnn) J.bp.le (bright_le u) d]

end Joined

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Joined
variable {a ω₀ β : ℝ} {C Y : Leaf a ω₀ β} (J : Joined C Y)
include J

variable (u : (C.size+Y.size)*(C.bend+Y.bend) ≤ 36*π)
include u

theorem coarse : C.M+Y.M ≤ |a| := by
  have h : |a| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith [C.band.lo,C.band.hi]
  apply improve_once h J.bp (J.M_le u)
  linarith only [mul_nonneg (sq_nonneg β) (J.pay_rough u),J.total_gauge,
    C.rough (le_add_of_nonneg_right Y.mn),Y.rough (le_add_of_nonneg_left C.mn)]

theorem small : C.M ≤ 1/2 := by
  have h : |a| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith [C.band.lo,C.band.hi]
  linarith [J.coarse u,Y.mn]

theorem other_small : Y.M ≤ 1/2 := by
  have h : |a| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith [C.band.lo,C.band.hi]
  linarith [J.coarse u,C.mn]

end Joined

end ClosedSimilarity.Paired

#print axioms ClosedSimilarity.Paired.Leaf.weight
#print axioms ClosedSimilarity.Paired.Leaf.gnn
#print axioms ClosedSimilarity.Paired.Leaf.dcoord
#print axioms ClosedSimilarity.Paired.Leaf.ddiff
#print axioms ClosedSimilarity.Paired.Leaf.mean_eq
#print axioms ClosedSimilarity.Paired.Leaf.weight_value
#print axioms ClosedSimilarity.Paired.Leaf.vol_bound
#print axioms ClosedSimilarity.Paired.Leaf.diff_jump
#print axioms ClosedSimilarity.Paired.Joined.total_mean
#print axioms ClosedSimilarity.Paired.Joined.total_weight
#print axioms ClosedSimilarity.Paired.Joined.total_vol
#print axioms ClosedSimilarity.Paired.Joined.pay_rough
#print axioms ClosedSimilarity.Paired.Joined.coarse
#print axioms ClosedSimilarity.Paired.Joined.small
#print axioms ClosedSimilarity.Paired.Joined.other_small
