import SolitonClassification.PeriodDiskEstimate
import SolitonClassification.StripProfileScales
import SolitonClassification.StripArclengthDomain

noncomputable section
open Complex Metric Set
open ClosedSimilarity.MeromorphicCurvature
namespace ClosedSimilarity.CurvatureStrip

private theorem im_control {w z:ℂ} :
    |w.im| ≤ |z.im|+dist w z := by
  have e : |(w-z).im|≤‖w-z‖ := Complex.abs_im_le_norm _
  rw [sub_im] at e
  rw [dist_eq_norm]
  calc |w.im|=|z.im+(w.im-z.im)| := by ring_nf
       _ ≤ _ := (abs_add_le _ _).trans (add_le_add_right e _)

/-- A holomorphic curvature on a strip of half-width 34 full arclength
periods is constant. The coefficients are the physical dilation and rotation
of the original closed curve, with no bound on their ratio assumed. -/
theorem holomorphic_strip_constant {a b:ℝ} (c:ClosedUnitFrenetCurve)
    (p:PeriodicSupportProfile a b c.period) (hk:p.k=c.k)
    {f:ℂ→ℂ} (af:AnalyticOnNhd ℂ f (strip (34*c.period)))
    (rep:∀t:ℝ,f (t:ℂ)=(p.k t:ℂ))
    (law:∀z∈strip (34*c.period), ordinaryResidual a b f z=0) :
    ∃K:ℝ,∀s,p.k s=K := by
  by_contra hn
  let L:=c.period
  have lp : 0<L := c.period_pos
  obtain ⟨M,m0,bd,x,hx,y,hy,osc⟩:=profile_oscillation p lp hn
  obtain ⟨base,ac,bc⟩:=profile_scales c p hk hn m0 bd
  have ac' : ‖(a:ℂ)‖≤M^4 := by simpa using ac
  have bc' : ‖(b:ℂ)‖≤L*M^5 := by simpa using bc
  have axis (s:ℝ) : (s:ℂ)∈strip (34*c.period) := by simpa [strip] using (by linarith : 0<34*c.period)
  have inStrip (s:ℝ) {w z:ℂ} (hw : w∈closedBall (s:ℂ) (32*L))
      (hz:z∈closedBall w L) : z∈strip (34*c.period) := by
    have wIm:=im_control (w:=w) (z:=(s:ℂ))
    simp only [ofReal_im,abs_zero,zero_add] at wIm
    have zIm:=im_control (w:=z) (z:=w)
    change dist w (s:ℂ)≤32*L at hw
    change dist z w≤L at hz
    change |z.im|<34*L
    linarith
  have dBound (s:ℝ) : ‖deriv p.k s‖ ≤ M/(2*L) := by
    have incl : closedBall (s:ℂ) (32*L)⊆strip (34*c.period) :=
      fun w hw=>inStrip s hw (mem_closedBall_self lp.le)
    have perDisk (w:ℂ) (hw:w∈sphere (s:ℂ) (32*L)) : ‖f w‖≤16*M := by
      have sub : closedBall w L⊆strip (34*c.period) := fun _ hz=>inStrip s (sphere_subset_closedBall hw) hz
      have h := RamifiedBounded.closed_period_disk_curvature_bound lp m0 base ac' bc'
        (af.mono sub) (fun z hz=>law z (sub (ball_subset_closedBall hz)))
      apply le_of_mul_le_mul_left (a:=L) _ lp
      linarith only [h]
    have h:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 (by positivity : 0<32*L)
      (af.differentiableOn.diffContOnCl_ball incl) perDisk
    simp only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,pow_one,one_mul] at h
    rw [restriction_derivative (fun t=>af _ (axis t)) rep s,Complex.norm_real] at h
    convert h using 1
    field_simp
    ring
  have close : |y-x|≤L := abs_le.mpr ⟨by linarith [hy.1,hx.2],by linarith [hx.1,hy.2]⟩
  have lips := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℝ)
    (f:=p.k) (fun s _=>(p.dk s).differentiableAt) (fun s _=>dBound s)
    (convex_Icc 0 L) hx hy
  change |p.k y-p.k x|≤ M/(2*L)*|y-x| at lips
  have small:=lips.trans (mul_le_mul_of_nonneg_left close (by positivity))
  have half : M/(2*L)*L=M/2 := by field_simp
  rw [half] at small
  have mpos : 0<M := pos_of_mul_pos_right (zero_lt_one.trans_le base) lp.le
  linarith

end ClosedSimilarity.CurvatureStrip
#print axioms ClosedSimilarity.CurvatureStrip.holomorphic_strip_constant
