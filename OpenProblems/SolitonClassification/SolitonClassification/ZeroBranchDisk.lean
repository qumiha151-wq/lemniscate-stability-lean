import SolitonClassification.ZeroAngleVerified
import SolitonClassification.NormalizedHalfArcRadius
import SolitonClassification.SeamDiskPerturbation
import SolitonClassification.RationalSeamMotion

noncomputable section
open Set Metric Complex SolitonClassification.Rotating ClosedSimilarity.SixfoldSector ClosedSimilarity.SeamAnnulus
namespace ClosedSimilarity.AxisReturn.ZeroAngle

private theorem variable_step {u : Triple} {δ : ℝ} (h : residual δ u=0) (s : ℝ) :
    Sixfold.Geometry.plotted u (s+2*u 2)=phase (2*δ)*Sixfold.Geometry.plotted u s := by
  let a:=seed u
  let T:=2*u 2
  have ret:=Sixfold.Tape.variable_seam_return h
  have p:=rotatingTrajectory_coordinate_periodic ret 2 (by decide) s
  have q:=rotatingTrajectory_coordinate_periodic ret 3 (by decide) s
  have θ:=rotatingTrajectory_angle_shift ret s
  change (⟨-rotatingP a (s+T),rotatingQ a (s+T)⟩:ℂ)*phase (rotatingAngle a (s+T))=
    phase (2*δ)*((⟨-rotatingP a s,rotatingQ a s⟩:ℂ)*phase (rotatingAngle a s))
  change rotatingP a (s+T)=rotatingP a s at p
  change rotatingQ a (s+T)=rotatingQ a s at q
  change rotatingAngle a (s+T)=rotatingAngle a s+2*δ at θ
  rw [p,q,θ,phase_add]
  ring

private theorem duration_bound {u : Triple} (hu : u∈closedBall center radius) : u 2∈Icc (0:ℝ) 5 := by
  have hr : ‖u-center‖≤radius := by simpa [Metric.mem_closedBall,dist_eq_norm] using hu
  have b:=(norm_le_pi_norm (u-center) 2).trans hr
  change |u 2-center 2|≤radius at b
  rw [show center 2=4.3391787008426892 by rfl] at b
  norm_num [radius,abs_le] at b
  exact ⟨(positive_time hu).le,by linarith⟩

/-- The images of the actual rational branch approximate the full disk
of algebraic Bernoulli radius, with a bound uniform in the seam angle. -/
theorem rational_branch_disk_distance (θ : AngleInterval) {p : ℤ} {q : ℕ}
    (cop : p.natAbs.Coprime q) (hq : 0<q) (hol : (q:ℝ)*(2*θ.val)=(p:ℝ)*(2*Real.pi)) :
    hausdorffDist (range (Sixfold.Geometry.plotted (branch θ))) (closedBall (0:ℂ) Bernoulli.d) ≤
      2*(Real.exp (17*5)+75)*|θ.val|+Real.pi*Bernoulli.d/q := by
  let θ₀ : AngleInterval := ⟨0,by norm_num [radius]⟩
  let v:=branch θ₀
  have hv := branch_spec θ₀
  have hz : residual 0 v=0 := hv.2.1
  have hu:=branch_spec θ
  have d0 : 0≤Bernoulli.d := Real.sqrt_nonneg _
  let z := fun x : ℝ=>Sixfold.Geometry.plotted v (v 2*x)
  have sq (s : ℝ) : ‖Sixfold.Geometry.plotted v s‖^2=
      rotatingX (seed v) s^2+rotatingY (seed v) s^2 := by
    rw [Complex.sq_norm,Sixfold.Geometry.plotted_coord,Complex.normSq_apply]
    change (-rotatingY (seed v) s)*(-rotatingY (seed v) s)+rotatingX (seed v) s*rotatingX (seed v) s=_
    ring
  have bounds:=zero_max_radius hv.1 hz
  have bound (x : ℝ) : ‖z x‖≤Bernoulli.d := by
    have b:=(sq _).trans_le (bounds.1 (v 2*x))
    change ‖Sixfold.Geometry.plotted v (v 2*x)‖≤Bernoulli.d
    nlinarith only [b,d0,norm_nonneg (Sixfold.Geometry.plotted v (v 2*x))]
  have at0 : ‖z 0‖=Bernoulli.d := by
    have b:=(sq 0).trans bounds.2
    simp only [z,mul_zero]
    nlinarith only [b,d0,norm_nonneg (Sixfold.Geometry.plotted v 0)]
  have mid:=(zero_midpoint hv.1 hz)
  have half : ‖z (1/2)‖=0 := by
    have b:=sq (v 2/2)
    rw [mid.1,mid.2] at b
    change ‖Sixfold.Geometry.plotted v (v 2*(1/2))‖=0
    rw [show v 2*(1/2)=v 2/2 by ring]
    nlinarith only [b,sq_nonneg (‖Sixfold.Geometry.plotted v (v 2/2)‖)]
  have cont : Continuous z := (Sixfold.Tape.plotted_continuous v).comp (continuous_const.mul continuous_id)
  apply disk_hausdorff_of_arc_approx (z₀:=z) (variable_step hu.2.1) (positive_time hu.1)
    (fun x=>by rw [Sixfold.Geometry.plotted_reflect]; simp) cop hq hol d0
    (by positivity) (fun x _=>bound x)
  · intro r hr
    exact isPreconnected_Icc.intermediate_value (show (1/2:ℝ)∈Icc 0 1 by constructor <;> norm_num)
      (show (0:ℝ)∈Icc 0 1 by constructor <;> norm_num) cont.norm.continuousOn
      (show r∈Icc ‖z (1/2)‖ ‖z 0‖ by rwa [half,at0])
  · intro x hx
    have near:=normalized_half_arc_radii (duration_bound hu.1) (duration_bound hv.1) hx
    have lip:=branch_lipschitz.dist_le_mul θ θ₀
    change dist (branch θ) v≤(1:ℝ)*|θ.val-0| at lip
    rw [one_mul,sub_zero] at lip
    exact near.trans (mul_le_mul_of_nonneg_left lip (by positivity))

theorem fixed_winding_disk_rate (p : ℤ) {q : ℕ} (hq : 0<q) (cop : p.natAbs.Coprime q)
    (θ : AngleInterval) (hol : (q:ℝ)*(2*θ.val)=(p:ℝ)*(2*Real.pi)) :
    hausdorffDist (range (Sixfold.Geometry.plotted (branch θ))) (closedBall (0:ℂ) Bernoulli.d) ≤
      (2*(Real.exp (17*5)+75)*abs (p:ℝ)*Real.pi + Real.pi*Bernoulli.d)/q := by
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  have turn : θ.val=(p:ℝ)*Real.pi/q := (eq_div_iff qp.ne').mpr (by linarith only [hol])
  apply (rational_branch_disk_distance θ cop hq hol).trans
  rw [turn,abs_div,abs_mul,abs_of_pos qp,abs_of_pos Real.pi_pos]
  exact le_of_eq (by ring)

end ClosedSimilarity.AxisReturn.ZeroAngle
#print axioms ClosedSimilarity.AxisReturn.ZeroAngle.rational_branch_disk_distance
#print axioms ClosedSimilarity.AxisReturn.ZeroAngle.fixed_winding_disk_rate
