import SolitonClassification.ThreeQuarterComplete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Set Filter MeasureTheory
namespace ClosedSimilarity.ThreeQuarter

private theorem derivative_bound {f g h : ℝ→ℝ} {M B : ℝ}
    (df : ∀t,HasDerivAt f (g t) t) (dg : ∀t,HasDerivAt g (h t) t)
    (hf : ∀t,|f t|≤M) (hh : ∀t,|h t|≤B) (t : ℝ) : |g t|≤2*M+B := by
  have non : 0≤B := (abs_nonneg _).trans (hh t)
  have dom : t≤t+1 := by linarith
  have osc (s:ℝ) (hs:s∈Icc t (t+1)) : |g s-g t|≤B := by
    have l:=(convex_Icc t (t+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _=>(dg x).hasDerivWithinAt) (fun x _=>by simpa only [Real.norm_eq_abs] using hh x)
      (left_mem_Icc.mpr dom) hs
    simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.1)] at l
    have a := mul_le_mul_of_nonneg_left (show s-t≤1 by linarith [hs.2]) non
    linarith
  have cg:Continuous g := continuous_iff_continuousAt.mpr fun s=>(dg s).continuousAt
  have up:=intervalIntegral.integral_mono_on (μ:=volume) dom (cg.intervalIntegrable ..) intervalIntegrable_const
    (fun s hs=>show g s≤g t+B by linarith [(abs_le.mp (osc s hs)).2])
  have lo:=intervalIntegral.integral_mono_on (μ:=volume) dom intervalIntegrable_const (cg.intervalIntegrable ..)
    (fun s hs=>show g t-B≤g s by linarith [(abs_le.mp (osc s hs)).1])
  have iq:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=t) (b:=t+1) (fun s _=>df s) (cg.intervalIntegrable ..)
  rw [iq,intervalIntegral.integral_const] at lo up
  simp only [show t+1-t=1 by ring,one_smul] at lo up
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (hf t)).2,(abs_le.mp (hf (t+1))).1],
    by linarith [(abs_le.mp (hf t)).1,(abs_le.mp (hf (t+1))).2]⟩

theorem state_bound_from_geometry {b M R : ℝ} {f : ℝ→State} (df : ∀s,HasDerivAt f (field b (f s)) s)
    (bounds : ∀s,|f s 0|≤M ∧ |f s 2|≤R ∧ |f s 3|≤R) : ∃S,∀s,‖f s‖≤S := by
  let B:=M^3/2+R+|b| * R
  have hm : 0≤M := (abs_nonneg _).trans (bounds 0).1
  have hr : 0≤R := (abs_nonneg _).trans (bounds 0).2.1
  have hb : 0≤B := by dsimp [B];positivity
  have hv (s:ℝ) : |f s 1|≤2*M+B := by
    apply derivative_bound (f:=fun s=>f s 0) (g:=fun s=>f s 1) (h:=fun s=> -(f s 0)^3/2-f s 2-b*f s 3)
      (fun s=>hasDerivAt_pi.mp (df s) 0) (fun s=>hasDerivAt_pi.mp (df s) 1) (fun s=>(bounds s).1) _ s
    intro t
    obtain ⟨hk,hp,hq⟩:=bounds t
    have a:=abs_sub (-(f t 0)^3/2) (f t 2)
    have c:=abs_sub (-(f t 0)^3/2-f t 2) (b*f t 3)
    rw [abs_div,abs_neg,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)] at a
    rw [abs_mul] at c
    dsimp [B]
    linarith [pow_le_pow_left₀ (abs_nonneg _) hk 3,mul_le_mul_of_nonneg_left hq (abs_nonneg b)]
  refine ⟨3*M+B+R,fun s=>(pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i=>?_⟩
  have hk := (bounds s).1
  have hp := (bounds s).2.1
  have hq := (bounds s).2.2
  have hu := hv s
  fin_cases i
  · exact hk.trans (by linarith)
  · exact hu.trans (by linarith)
  · exact hp.trans (by linarith)
  · exact hq.trans (by linarith)

theorem complete_geometric_halfspace {b c M R : ℝ} {f : ℝ→State} (hc : c^4=2)
    (df : ∀s,HasDerivAt f (field b (f s)) s)
    (bounds : ∀s,|f s 0|≤M ∧ |f s 2|≤R ∧ |f s 3|≤R) (side : ∀s,-(3/4)≤f s 0/c) :
    ∀s,f s=equilibrium c := by
  obtain ⟨S,cap⟩:=state_bound_from_geometry df bounds
  exact complete_halfspace hc df cap side

/-- Every noncircle whole-line support profile with bounded curvature and radius
strictly crosses both three-quarter circle-curvature thresholds. -/
theorem two_curvature_excursions {b c M R : ℝ} {f : ℝ→State} (hc : c^4=2) (positive : 0<c)
    (df : ∀s,HasDerivAt f (field b (f s)) s)
    (bounds : ∀s,|f s 0|≤M ∧ |f s 2|≤R ∧ |f s 3|≤R)
    (nc : ¬∃k, k^4=2 ∧ ∀s,f s=equilibrium k) :
    (∃s,f s 0< -3*c/4) ∧ (∃s,3*c/4<f s 0) := by
  constructor
  · by_contra! no
    apply nc
    refine ⟨c,hc,complete_geometric_halfspace hc df bounds (fun s=>(le_div_iff₀ positive).mpr ?_)⟩
    linarith [no s]
  · by_contra! no
    have hn : (-c)^4=2 := by calc
      (-c)^4=c^4 := by ring
      _=2 := hc
    apply nc
    refine ⟨-c,hn,complete_geometric_halfspace hn df bounds (fun s=>(le_div_iff_of_neg (neg_lt_zero.mpr positive)).mpr ?_)⟩
    linarith [no s]

#print axioms complete_geometric_halfspace
#print axioms two_curvature_excursions
end ClosedSimilarity.ThreeQuarter
