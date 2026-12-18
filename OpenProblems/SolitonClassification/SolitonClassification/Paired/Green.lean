import SolitonClassification.Paired.Leaf

/-! # An estimate from both ends of a turning arc -/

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

theorem mono : MonotoneOn C.θ (Icc C.l C.r) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) C.cθ.continuousOn
  · exact fun s _ => (C.dθ s).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro u hu
  rw [(C.dθ u).deriv]
  exact C.kn u hu

def test (b s : ℝ) := C.u s*cos (C.θ s-b)-C.ξ s*sin (C.θ s-b)

theorem ctest (b : ℝ) : Continuous (C.test b) := by
  have cu := C.cu
  have cξ := C.cξ
  have cθ := C.cθ
  unfold test
  fun_prop

theorem dtest (b : ℝ) (hs : s ∈ Ioo C.l C.r) :
    HasDerivAt (C.test b) (-C.Q s*sin (C.θ s-b)) s := by
  have d := (C.dθ s).sub_const b
  apply (((C.du hs).mul d.cos).sub ((C.dξ hs).mul d.sin)).congr_deriv
  ring

theorem split (s : ℝ) : C.u s*sin (ω₀*π)=C.test 0 s*sin (ω₀*π-C.θ s)+
    C.test (ω₀*π) s*sin (C.θ s) := by
  have h : sin (ω₀*π)=sin (C.θ s)*cos (ω₀*π-C.θ s)+
      cos (C.θ s)*sin (ω₀*π-C.θ s) := by rw [←sin_add,add_sub_cancel]
  rw [h,test,test,sub_zero,show C.θ s-ω₀*π= -(ω₀*π-C.θ s) by ring,cos_neg,sin_neg]
  ring

theorem test_bound {w x y b v : ℝ} (il : C.l ≤ x) (ir : y ≤ C.r) (ij : x ≤ y)
    (h : ∀ z ∈ Ioo x y, |sin (C.θ z-b)| * |w| ≤ v) :
    |(C.test b y-C.test b x)*w| ≤ v*(∫ z in x..y,|C.Q z|) := by
  rw [sub_mul,←intervalIntegral.integral_const_mul]
  apply transport_abs ij ((C.ctest b).mul_const w) (continuous_const.mul C.cQ.abs)
  intro z hz
  have i : z ∈ Ioo C.l C.r := ⟨il.trans_lt hz.1,hz.2.trans_le ir⟩
  refine ⟨_,(C.dtest b i).mul_const w,?_⟩
  rw [abs_mul,abs_mul,abs_neg,mul_assoc,Pi.mul_apply,mul_comm v]
  exact mul_le_mul_of_nonneg_left (h z hz) (abs_nonneg _)

theorem from_left (hs : s ∈ Ioo C.l C.r) :
    |C.test 0 s*sin (ω₀*π-C.θ s)| ≤ ω₀*sin (C.x s)*(∫ z in C.l..s,|C.Q z|) := by
  have e : C.test 0 C.l=0 := by simp [test,C.ul,C.left]
  have i : C.test 0 s=C.test 0 s-C.test 0 C.l := by rw [e,sub_zero]
  rw [i]
  apply C.test_bound le_rfl hs.2.le hs.1.le
  intro z hz
  rw [sub_zero]
  have j : z ∈ Ioo C.l C.r := ⟨hz.1,hz.2.trans hs.2⟩
  exact C.band.sine_pair (C.θi z j).1.le
    (C.mono (Ioo_subset_Icc_self j) (Ioo_subset_Icc_self hs) hz.2.le) (C.θi s hs).2.le

theorem from_right (hs : s ∈ Ioo C.l C.r) :
    |C.test (ω₀*π) s*sin (C.θ s)| ≤ ω₀*sin (C.x s)*(∫ z in s..C.r,|C.Q z|) := by
  have e : C.test (ω₀*π) C.r=0 := by simp [test,C.ur,C.right]
  have i : C.test (ω₀*π) s= -(C.test (ω₀*π) C.r-C.test (ω₀*π) s) := by rw [e,zero_sub,neg_neg]
  rw [i,neg_mul,abs_neg]
  apply C.test_bound hs.1.le le_rfl hs.2.le
  intro z hz
  rw [show C.θ z-ω₀*π= -(ω₀*π-C.θ z) by ring,sin_neg,abs_neg]
  have j : z ∈ Ioo C.l C.r := ⟨hs.1.trans hz.1,hz.2⟩
  exact C.band.sine_pair_right (C.θi s hs).1.le
    (C.mono (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self j) hz.1.le) (C.θi z j).2.le

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

def M := 6/5*(∫ s in C.l..C.r,|C.Q s|)
def bend := ∫ s in C.l..C.r,C.k s^2
def cost := ∫ s in C.l..C.r,C.Q s^2

theorem mn : 0 ≤ C.M :=
  mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg C.lr.le (fun _ _ => abs_nonneg _))
theorem bn : 0 ≤ C.bend :=
  intervalIntegral.integral_nonneg C.lr.le (fun _ _ => sq_nonneg _)
theorem cn : 0 ≤ C.cost :=
  intervalIntegral.integral_nonneg C.lr.le (fun _ _ => sq_nonneg _)

theorem msq : C.M^2 ≤ (6/5)^2*(C.r-C.l)*C.cost := by
  have j := LowBending.interval_integral_mul_sq_le (continuous_const (y := (1:ℝ)))
    C.cQ.abs C.lr.le
  simp only [one_mul,one_pow,sq_abs,intervalIntegral.integral_const,smul_eq_mul,mul_one] at j
  rw [M,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left j (sq_nonneg _)

/-- What is needed of the Dirichlet estimate. -/
def Captured := ∀ s ∈ Ioo C.l C.r,|C.u s| ≤ C.M*(K a (C.t s)^2/2)

theorem f_near (h : C.Captured) (hs : s ∈ Ioo C.l C.r) : |C.f s^2-1| ≤ C.M := by
  have i := h s hs
  have q := C.Kp hs
  rw [C.displacement hs,C.rescale hs,mul_pow,←sub_one_mul,abs_div,abs_mul,
    abs_of_pos (sq_pos_of_pos q),abs_of_pos (two_pos : (0:ℝ)<2)] at i
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos q)
  linarith

theorem f_upper (h : C.Captured) (hs : s ∈ Ioo C.l C.r) : C.f s ≤ 1+C.M/2 := by
  linarith [(abs_le.mp (C.f_near h hs)).2,sq_nonneg (C.f s-1)]

theorem green (hs : s ∈ Ioo C.l C.r) :
    |C.u s| * |sin (ω₀*π)| ≤ ω₀*C.t s^2*(∫ z in C.l..C.r,|C.Q z|) := by
  rw [←abs_mul,C.split,t,hgt_sq (Ioo_subset_Icc_self (C.xi hs))]
  have i := add_le_add (C.from_left hs) (C.from_right hs)
  rw [←mul_add,intervalIntegral.integral_add_adjacent_intervals
    (C.cQ.abs.intervalIntegrable _ _) (C.cQ.abs.intervalIntegrable _ _)] at i
  exact (abs_add_le _ _).trans i

theorem captured : C.Captured := by
  intro s hs
  have i := C.green hs
  have j := (C.band.K2 (C.rect hs)).1
  have q : 0 ≤ ∫ z in C.l..C.r,|C.Q z| :=
    intervalIntegral.integral_nonneg C.lr.le (fun _ _ => abs_nonneg _)
  unfold M
  have k := mul_le_mul_of_nonneg_left C.band.side (abs_nonneg (C.u s))
  have w := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right C.band.ω₀_range.2 (sq_nonneg (C.t s))) q
  linarith only [i,k,w,mul_nonneg (sq_nonneg (C.t s)) q,mul_le_mul_of_nonneg_right j q]

end Leaf

end ClosedSimilarity.Paired

#print axioms ClosedSimilarity.Paired.Leaf.mono
#print axioms ClosedSimilarity.Paired.Leaf.dtest
#print axioms ClosedSimilarity.Paired.Leaf.split
#print axioms ClosedSimilarity.Paired.Leaf.from_left
#print axioms ClosedSimilarity.Paired.Leaf.from_right
#print axioms ClosedSimilarity.Paired.Leaf.mn
#print axioms ClosedSimilarity.Paired.Leaf.bn
#print axioms ClosedSimilarity.Paired.Leaf.msq
#print axioms ClosedSimilarity.Paired.Leaf.f_near
#print axioms ClosedSimilarity.Paired.Leaf.f_upper
#print axioms ClosedSimilarity.Paired.Leaf.green
#print axioms ClosedSimilarity.Paired.Leaf.captured
