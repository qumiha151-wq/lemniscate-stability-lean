import SolitonClassification.Endpoint.Closure

/-! # Two-sided control at any observation angle -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Endpoint

namespace Band
variable {a ω₀ t : ℝ} (b : Band a ω₀)
include b

theorem sine_scale {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ π) : sin z ≤ ω₀*sin (z/ω₀) := by
  let f (u : ℝ) := ω₀*sin (u/ω₀)-sin u
  have d (u : ℝ) : HasDerivAt f (cos (u/ω₀)-cos u) u := by
    apply ((((hasDerivAt_id' u).div_const ω₀).sin.const_mul ω₀).sub (hasDerivAt_sin u)).congr_deriv
    have h := b.pos
    field_simp
  have c : Continuous f := continuous_iff_continuousAt.mpr fun u => (d u).continuousAt
  have mono : MonotoneOn f (Icc 0 π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) c.continuousOn
    · exact fun u _ => (d u).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro u hu
    rw [(d u).deriv]
    exact sub_nonneg.mpr (cos_le_cos_of_nonneg_of_le_pi (div_nonneg hu.1.le b.pos.le)
      hu.2.le (div_le_self hu.1.le (by linarith [b.ω₀_range])))
  have e := mono (left_mem_Icc.mpr pi_pos.le) (show z ∈ Icc 0 π from ⟨lo,hi⟩) lo
  simpa only [f,zero_div,sin_zero,mul_zero,sub_zero,sub_nonneg] using e

theorem sine_small {u v : ℝ} (i : 0 ≤ u) (j : u ≤ v) (k : v ≤ ω₀*π/2) :
    |sin u| ≤ ω₀*sin (v/ω₀) := by
  have z : u ≤ π := by
    linarith [mul_le_mul_of_nonneg_right b.ω₀_range.2 pi_pos.le,pi_pos]
  rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi i z)]
  apply (b.sine_scale i z).trans
  apply mul_le_mul_of_nonneg_left _ b.pos.le
  apply sin_le_sin_of_le_of_le_pi_div_two _ _ (div_le_div_of_nonneg_right j b.pos.le)
  · linarith [div_nonneg i b.pos.le,pi_pos]
  rw [div_le_iff₀ b.pos]
  linarith

end Band

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Band
variable {a ω₀ t : ℝ} (b : Band a ω₀)
include b

theorem reflect_sine (v : ℝ) : sin ((ω₀*π-v)/ω₀)=sin (v/ω₀) := by
  rw [sub_div,mul_div_cancel_left₀ _ b.pos.ne',sin_pi_sub]

/-- The sine of the observation angle controls the entire Green kernel,
including points on the other side of the midpoint. -/
theorem sine_pair {u v : ℝ} (i : 0 ≤ u) (j : u ≤ v) (k : v ≤ ω₀*π) :
    |sin u| * |sin (ω₀*π-v)| ≤ ω₀*sin (v/ω₀) := by
  rcases le_total v (ω₀*π/2) with h|h
  · exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
      (b.sine_small i j h)
  have q := b.sine_small (sub_nonneg.mpr k) le_rfl
    (show ω₀*π-v ≤ ω₀*π/2 by linarith)
  rw [b.reflect_sine v] at q
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans q

theorem sine_pair_right {u v : ℝ} (i : 0 ≤ v) (j : v ≤ u) (k : u ≤ ω₀*π) :
    |sin (ω₀*π-u)| * |sin v| ≤ ω₀*sin (v/ω₀) := by
  have q := b.sine_pair (sub_nonneg.mpr k) (sub_le_sub_left j (ω₀*π))
    (sub_le_self _ i)
  rwa [sub_sub_cancel,b.reflect_sine v] at q

end Band

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Arc
variable {a ω₀ l r s : ℝ} (C : Arc a ω₀ l r)

theorem mono : MonotoneOn C.θ (Icc l r) := by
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

theorem dtest (b : ℝ) (hs : s ∈ Ioo l r) :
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

end Arc

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Arc
variable {a ω₀ l r s : ℝ} (C : Arc a ω₀ l r)

theorem test_bound {w x y b v : ℝ} (il : l ≤ x) (ir : y ≤ r) (ij : x ≤ y)
    (h : ∀ z ∈ Ioo x y, |sin (C.θ z-b)| * |w| ≤ v) :
    |(C.test b y-C.test b x)*w| ≤ v*(∫ z in x..y,|C.Q z|) := by
  rw [sub_mul,←intervalIntegral.integral_const_mul]
  apply transport_abs ij ((C.ctest b).mul_const w) (continuous_const.mul C.cQ.abs)
  intro z hz
  have i : z ∈ Ioo l r := ⟨il.trans_lt hz.1,hz.2.trans_le ir⟩
  refine ⟨_,(C.dtest b i).mul_const w,?_⟩
  rw [abs_mul,abs_mul,abs_neg,mul_assoc,Pi.mul_apply,mul_comm v]
  exact mul_le_mul_of_nonneg_left (h z hz) (abs_nonneg _)

theorem from_left (hs : s ∈ Ioo l r) :
    |C.test 0 s*sin (ω₀*π-C.θ s)| ≤ ω₀*sin (C.x s)*(∫ z in l..s,|C.Q z|) := by
  have e : C.test 0 l=0 := by simp [test,C.ul,C.left]
  have i : C.test 0 s=C.test 0 s-C.test 0 l := by rw [e,sub_zero]
  rw [i]
  apply C.test_bound le_rfl hs.2.le hs.1.le
  intro z hz
  rw [sub_zero]
  have j : z ∈ Ioo l r := ⟨hz.1,hz.2.trans hs.2⟩
  exact C.band.sine_pair (C.θi z j).1.le
    (C.mono (Ioo_subset_Icc_self j) (Ioo_subset_Icc_self hs) hz.2.le) (C.θi s hs).2.le

theorem from_right (hs : s ∈ Ioo l r) :
    |C.test (ω₀*π) s*sin (C.θ s)| ≤ ω₀*sin (C.x s)*(∫ z in s..r,|C.Q z|) := by
  have e : C.test (ω₀*π) r=0 := by simp [test,C.ur,C.right]
  have i : C.test (ω₀*π) s= -(C.test (ω₀*π) r-C.test (ω₀*π) s) := by rw [e,zero_sub,neg_neg]
  rw [i,neg_mul,abs_neg]
  apply C.test_bound hs.1.le le_rfl hs.2.le
  intro z hz
  rw [show C.θ z-ω₀*π= -(ω₀*π-C.θ z) by ring,sin_neg,abs_neg]
  have j : z ∈ Ioo l r := ⟨hs.1.trans hz.1,hz.2⟩
  exact C.band.sine_pair_right (C.θi s hs).1.le
    (C.mono (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self j) hz.1.le) (C.θi z j).2.le

end Arc

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Arc
variable {a ω₀ l r s : ℝ} (C : Arc a ω₀ l r)

theorem green (hs : s ∈ Ioo l r) :
    |C.u s| * |sin (ω₀*π)| ≤ ω₀*C.t s^2*(∫ z in l..r,|C.Q z|) := by
  rw [←abs_mul,C.split,t,hgt_sq (Ioo_subset_Icc_self (C.xi hs))]
  have i := add_le_add (C.from_left hs) (C.from_right hs)
  rw [←mul_add,intervalIntegral.integral_add_adjacent_intervals
    (C.cQ.abs.intervalIntegrable _ _) (C.cQ.abs.intervalIntegrable _ _)] at i
  exact (abs_add_le _ _).trans i

theorem captured : C.Captured := by
  intro s hs
  have i := C.green hs
  have j := (C.band.K2 (C.rect hs)).1
  have q : 0 ≤ ∫ z in l..r,|C.Q z| :=
    intervalIntegral.integral_nonneg C.lr.le (fun _ _ => abs_nonneg _)
  unfold M
  have k := mul_le_mul_of_nonneg_left C.band.side (abs_nonneg (C.u s))
  have w := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right C.band.ω₀_range.2 (sq_nonneg (C.t s))) q
  linarith only [i,k,w,mul_nonneg (sq_nonneg (C.t s)) q,mul_le_mul_of_nonneg_right j q]

theorem final_estimates : r-l ≤ 6.25 ∧ ∀ s ∈ Ioo l r,|C.error s| ≤ 0.12* |a| :=
  ⟨C.short C.captured,fun _ hs => C.support_error C.captured hs⟩

end Arc

end ClosedSimilarity.Endpoint

#print axioms ClosedSimilarity.Endpoint.Band.sine_scale
#print axioms ClosedSimilarity.Endpoint.Band.sine_small
#print axioms ClosedSimilarity.Endpoint.Band.sine_pair
#print axioms ClosedSimilarity.Endpoint.Band.sine_pair_right
#print axioms ClosedSimilarity.Endpoint.Arc.mono
#print axioms ClosedSimilarity.Endpoint.Arc.dtest
#print axioms ClosedSimilarity.Endpoint.Arc.split
#print axioms ClosedSimilarity.Endpoint.Arc.from_left
#print axioms ClosedSimilarity.Endpoint.Arc.from_right
#print axioms ClosedSimilarity.Endpoint.Arc.green
#print axioms ClosedSimilarity.Endpoint.Arc.captured
#print axioms ClosedSimilarity.Endpoint.Arc.final_estimates
