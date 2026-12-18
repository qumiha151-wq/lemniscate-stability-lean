import SolitonClassification.Endpoint.Green

/-! # Endpoint mismatch and a zero-mean projection -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Endpoint

namespace Arc
variable {a ω₀ l r s : ℝ} (C : Arc a ω₀ l r)

theorem ηl : C.η l = -a*slope a ω₀ := by
  rw [η,C.zl,C.tl,C.xl,cos_zero,G,J₂,slope]
  ring
theorem ηr : C.η r = a*slope a ω₀ := by
  rw [η,C.zr,C.tr,C.xr,cos_pi,G,J₂,slope]
  ring

def mid (s : ℝ) := C.θ s-ω₀*π/2
def testCos (s : ℝ) := cos (C.mid s)
def coord (s : ℝ) := C.z s*C.testCos s+C.w s*sin (C.mid s)
def diff (s : ℝ) := C.η s*C.testCos s+C.ν s*sin (C.mid s)

theorem cmid : Continuous C.mid := C.cθ.sub continuous_const
theorem dmid (s : ℝ) : HasDerivAt C.mid (C.k s) s := (C.dθ s).sub_const _
theorem ctestCos : Continuous C.testCos := by
  have m := C.cmid; unfold testCos; fun_prop
theorem cdiff : Continuous C.diff := by
  have m := C.cmid
  have q := C.ctestCos
  have h := C.cν
  have g := C.cη
  unfold diff
  fun_prop
theorem dcoord (s : ℝ) : HasDerivAt C.coord (C.testCos s) s := by
  apply (((C.dz s).mul (C.dmid s).cos).add ((C.dw s).mul (C.dmid s).sin)).congr_deriv
  unfold testCos
  ring
theorem ddiff (hs : s ∈ Ioo l r) : HasDerivAt C.diff (C.error s*C.testCos s) s := by
  apply (((C.dη hs).mul (C.dmid s).cos).add ((C.dν hs).mul (C.dmid s).sin)).congr_deriv
  unfold testCos
  ring

end Arc

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

def edgeCos (w : ℝ) := -cos (w*π/2)

theorem Band.edge_pos {a ω₀ : ℝ} (b : Band a ω₀) : 1/2 ≤ edgeCos ω₀ := by
  unfold edgeCos
  linarith [b.cos_edge]

/-- A sharp estimate for a zero-mean function taking values in [-c,1].
Only the pointwise inequality is needed. -/
theorem majorant {c x : ℝ} (h : 0 ≤ c) (i : -c ≤ x) (j : x ≤ 1) :
    (1+c)* |x| ≤ 2*c+(1-c)*x := by
  rcases le_total 0 x with e|e
  · rw [abs_of_nonneg e]
    linarith [mul_le_of_le_one_right h j]
  rw [abs_of_nonpos e]
  linarith

namespace Arc
variable {a ω₀ l r s : ℝ} (C : Arc a ω₀ l r)

theorem mid_bound (hs : s ∈ Ioo l r) : -edgeCos ω₀ ≤ C.testCos s := by
  rw [edgeCos,neg_neg,testCos,←cos_abs (C.mid s)]
  have i : |C.mid s| ≤ ω₀*π/2 := by
    rw [abs_le,mid]
    constructor <;> linarith [(C.θi s hs).1,(C.θi s hs).2]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith [mul_le_mul_of_nonneg_right C.band.ω₀_range.2 pi_pos.le,pi_pos]) i

theorem weight (hs : s ∈ Ioo l r) : (1+edgeCos ω₀)* |C.testCos s| ≤
    2*edgeCos ω₀+(1-edgeCos ω₀)*C.testCos s :=
  majorant (by linarith [C.band.edge_pos]) (C.mid_bound hs) (cos_le_one _)

end Arc

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Arc
variable {a ω₀ l r s : ℝ} (C : Arc a ω₀ l r)

theorem mean_zero : (∫ s in l..r,C.testCos s)=0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => C.dcoord s)
    (C.ctestCos.intervalIntegrable _ _)]
  simp [coord,C.zl,C.zr,C.wl,C.wr]

theorem cost_weight :
    (∫ s in l..r,2*edgeCos ω₀+(1-edgeCos ω₀)*C.testCos s) = 2*edgeCos ω₀*(r-l) := by
  have f : Continuous (fun _ : ℝ => 2*edgeCos ω₀) := continuous_const
  have g : Continuous (fun s => (1-edgeCos ω₀)*C.testCos s) := continuous_const.mul C.ctestCos
  rw [intervalIntegral.integral_add (f.intervalIntegrable _ _) (g.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul (1-edgeCos ω₀),C.mean_zero,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem jump : C.diff r-C.diff l= -(2*edgeCos ω₀*a*slope a ω₀) := by
  have i : C.mid l= -(ω₀*π/2) := by rw [mid,C.left,zero_sub]
  have j : C.mid r= ω₀*π/2 := by rw [mid,C.right];ring
  rw [diff,diff,C.ηl,C.ηr,C.νl,C.νr,testCos,testCos,i,j,cos_neg,edgeCos]
  ring

end Arc

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Arc
variable {a ω₀ l r s : ℝ} (C : Arc a ω₀ l r)

theorem gap : (1+edgeCos ω₀)* |C.diff r-C.diff l| ≤
    0.12* |a| *(2*edgeCos ω₀*(r-l)) := by
  have h : 0 < 1+edgeCos ω₀ := by linarith [C.band.edge_pos]
  rw [←C.cost_weight,←intervalIntegral.integral_const_mul,
    ←abs_of_pos h,←abs_mul,mul_sub]
  have g : Continuous (fun s => 0.12* |a| *(2*edgeCos ω₀+(1-edgeCos ω₀)*C.testCos s)) :=
    continuous_const.mul (continuous_const.add (continuous_const.mul C.ctestCos))
  apply transport_abs C.lr.le (continuous_const.mul C.cdiff) g
  intro s hs
  refine ⟨_,(C.ddiff hs).const_mul (1+edgeCos ω₀),?_⟩
  rw [abs_mul,abs_of_pos h,abs_mul,mul_left_comm]
  exact mul_le_mul (C.final_estimates.2 s hs) (C.weight hs)
    (mul_nonneg h.le (abs_nonneg _)) (by positivity)

end Arc

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Arc
variable {a ω₀ l r s : ℝ} (C : Arc a ω₀ l r)

include C

theorem vanish : a=0 := by
  have h := C.gap
  have b := C.band.edge_pos
  have g := C.band.edge
  have u := C.final_estimates.1
  have e : 0 < edgeCos ω₀ := by linarith
  have w : 0 < slope a ω₀ := by linarith
  rw [C.jump,abs_neg,abs_mul,abs_mul,abs_of_pos w,
    abs_of_pos (show 0 < 2*edgeCos ω₀ by positivity)] at h
  by_contra j
  have d : 0 < 2*edgeCos ω₀* |a| := mul_pos (by positivity) (abs_pos.mpr j)
  have f : (1+edgeCos ω₀)*slope a ω₀ ≤ 0.12*(r-l) := by
    apply le_of_mul_le_mul_left _ d
    linarith only [h]
  linarith [mul_le_mul_of_nonneg_right b w.le]

theorem frequency : ω₀=3/2 := by
  have h := C.band.eq
  rw [C.vanish,X] at h
  nlinarith [C.band.pos]

theorem exact_turn : (∫ s in l..r,C.k s)=3*π/2 := by
  rw [C.turn_integral,C.frequency]
  ring

end Arc

end ClosedSimilarity.Endpoint

#print axioms ClosedSimilarity.Endpoint.Arc.ηl
#print axioms ClosedSimilarity.Endpoint.Arc.ηr
#print axioms ClosedSimilarity.Endpoint.Arc.dcoord
#print axioms ClosedSimilarity.Endpoint.Arc.ddiff
#print axioms ClosedSimilarity.Endpoint.majorant
#print axioms ClosedSimilarity.Endpoint.Arc.weight
#print axioms ClosedSimilarity.Endpoint.Arc.mean_zero
#print axioms ClosedSimilarity.Endpoint.Arc.cost_weight
#print axioms ClosedSimilarity.Endpoint.Arc.jump
#print axioms ClosedSimilarity.Endpoint.Arc.gap
#print axioms ClosedSimilarity.Endpoint.Arc.vanish
#print axioms ClosedSimilarity.Endpoint.Arc.frequency
#print axioms ClosedSimilarity.Endpoint.Arc.exact_turn
