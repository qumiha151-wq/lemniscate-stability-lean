import SolitonClassification.ZeroAngleRadiusMinimum
import SolitonClassification.ZeroBranchDisk
import SolitonClassification.DistinctMirrorRadii

noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Set Metric Filter Complex SolitonClassification.Rotating ClosedSimilarity.SixfoldSector
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def physicalImage (θ : ℝ) := range (Sixfold.Geometry.plotted (realBranch θ))

private theorem full_image_minimum {θ m : ℝ}
    (mmin : IsMinOn (supportSquare θ) (Icc 0 (realBranch θ 2)) m) :
    infDist (0:ℂ) (physicalImage θ)=Real.sqrt (supportSquare θ m) ∧
      Bornology.IsBounded (physicalImage θ) := by
  let u:=realBranch θ
  let z:=Sixfold.Geometry.plotted u
  let T:=u 2
  have root:= (branch_spec (clipAngle θ)).2.1
  have twist (s : ℝ) : z (s+2*T)=phase (2*(clipAngle θ).val)*z s := by
    have ret:=Sixfold.Tape.variable_seam_return root
    have p:=rotatingTrajectory_coordinate_periodic ret 2 (by decide) s
    have q:=rotatingTrajectory_coordinate_periodic ret 3 (by decide) s
    have angle:=rotatingTrajectory_angle_shift ret s
    change (⟨-rotatingP (seed u) (s+2*T),rotatingQ (seed u) (s+2*T)⟩:ℂ)*phase (rotatingAngle (seed u) (s+2*T))=_
    change rotatingP (seed u) (s+2*T)=rotatingP (seed u) s at p
    change rotatingQ (seed u) (s+2*T)=rotatingQ (seed u) s at q
    change rotatingAngle (seed u) (s+2*T)=rotatingAngle (seed u) s+2*(clipAngle θ).val at angle
    rw [p,q,angle,phase_add]
    change _=phase (2*(clipAngle θ).val)*((⟨-rotatingP (seed u) s,rotatingQ (seed u) s⟩:ℂ)*phase (rotatingAngle (seed u) s))
    ring
  have size (s : ℝ) : Real.sqrt (supportSquare θ s)=‖z s‖ := by
    rw [show supportSquare θ s=‖z s‖^2 from (Sixfold.Tape.plotted_norm_squared u s).symm,Real.sqrt_sq (norm_nonneg _)]
  have tpos : 0<T := (physical_duration θ).1
  obtain ⟨s,_,smax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr tpos.le)
    (Sixfold.Tape.plotted_continuous u).norm.continuousOn
  have bound:=ClosedSimilarity.SeamAnnulus.full_radial_bounds tpos twist
    (fun t=>by change ‖Sixfold.Geometry.plotted u (-t)‖=_;rw [Sixfold.Geometry.plotted_reflect];simp [z])
    (a:=‖z m‖) (b:=‖z s‖) (fun t ht=>⟨by rw [←size,←size];exact Real.sqrt_le_sqrt (mmin ht),smax ht⟩)
  change infDist 0 (range z)=_ ∧ Bornology.IsBounded (range z)
  constructor
  · rw [size]
    apply le_antisymm
    · simpa using (infDist_le_dist_of_mem (x:=(0:ℂ)) (mem_range_self m : z m∈range z))
    · apply (le_infDist (range_nonempty z)).mpr
      intro w hw
      simpa using (bound hw).1
  · apply (isBounded_closedBall (x:=(0:ℂ)) (r:=‖z s‖)).subset
    intro w hw
    simpa only [mem_closedBall,dist_zero_right] using (bound hw).2

/-- The distance is measured to the complete physical image, including every reflected
and rotated arc. Its ratio to the magnitude of the seam angle has a positive limit. -/
theorem full_image_hole :
    ∃c : ℝ,1/3<c ∧ c<1/2 ∧ Tendsto (fun θ=>infDist (0:ℂ) (physicalImage θ)/|θ|)
      (𝓝[≠] 0) (𝓝 c) := by
  obtain ⟨s,c,_,lo,hi,all,lim⟩:=minimum_radius_linear
  refine ⟨c,lo,hi,lim.congr' ?_⟩
  filter_upwards [nhdsWithin_le_nhds all] with θ h
  rw [(full_image_minimum h.2.2.1).1]

theorem disk_distance_lower_bound :
    ∀ᶠθ : ℝ in 𝓝[≠] 0, |θ|/3≤hausdorffDist (physicalImage θ) (closedBall (0:ℂ) Bernoulli.d) := by
  obtain ⟨_,lo,_,lim⟩:=full_image_hole
  obtain ⟨s,_,_,_,_,all,_⟩:=minimum_radius_linear
  have origin : (0:ℂ)∈closedBall (0:ℂ) Bernoulli.d := mem_closedBall_self Bernoulli.d_pos.le
  have nonzero : ∀ᶠθ : ℝ in 𝓝[≠] 0,θ≠0 := self_mem_nhdsWithin
  filter_upwards [tendsto_const_nhds.eventually_lt lim lo,nhdsWithin_le_nhds all,nonzero] with θ h m hn
  have B:=(full_image_minimum m.2.2.1).2
  have fin:=hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨0,origin⟩ (range_nonempty _)
    (isBounded_closedBall (x:=(0:ℂ)) (r:=Bernoulli.d)) B
  have D:=infDist_le_hausdorffDist_of_mem origin fin
  rw [hausdorffDist_comm] at D
  exact (show |θ|/3 ≤ infDist (0:ℂ) (physicalImage θ) by
    have h':=(lt_div_iff₀ (abs_pos.mpr hn)).mp h
    linarith).trans D

/-- At every fixed nonzero signed turning number the Hausdorff approximation rate is
sharp along all sufficiently large reduced denominators. -/
theorem fixed_winding_disk_two_sided (p : ℤ) (hp : p≠0) :
    ∀ᶠq : ℕ in atTop, p.natAbs.Coprime q →
    let H:=hausdorffDist (physicalImage ((p:ℝ)*Real.pi/q)) (closedBall (0:ℂ) Bernoulli.d)
    |(p:ℝ)| * Real.pi/(3*q)≤H ∧
    H≤(2*(Real.exp (17*5)+75)*|(p:ℝ)| * Real.pi+Real.pi*Bernoulli.d)/q := by
  let a : ℝ:=(p:ℝ)*Real.pi
  have dz : a≠0 := mul_ne_zero (by exact_mod_cast hp) Real.pi_ne_zero
  have inputs : Tendsto (fun q : ℕ=>a/(q:ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat a,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℕ)] with q hq
    exact div_ne_zero dz (by exact_mod_cast Nat.ne_of_gt hq : (q:ℝ)≠0)
  have small : ∀ᶠx : ℝ in 𝓝[≠] 0,|x|<radius := nhdsWithin_le_nhds
    ((isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num [radius]))
  filter_upwards [inputs disk_distance_lower_bound,inputs small,eventually_ge_atTop (1:ℕ)]
    with q low hδ hq
  intro cop
  have qpos : (0:ℝ)<q := by exact_mod_cast hq
  let θ:=clipAngle (a/(q:ℝ))
  have exactAngle : θ.val=a/q := by
    change min radius (max (-radius) (a/q))=a/q
    rw [max_eq_right (abs_le.mp hδ.le).1,min_eq_right (abs_le.mp hδ.le).2]
  have hol : (q:ℝ)*(2*θ.val)=(p:ℝ)*(2*Real.pi) := by rw [exactAngle];dsimp [a];field_simp
  have upper:=fixed_winding_disk_rate p hq cop θ hol
  dsimp only
  refine ⟨?_,upper⟩
  apply le_trans _ low
  dsimp only [a]
  rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos qpos]
  exact le_of_eq (by ring)

#print axioms fixed_winding_disk_two_sided
#print axioms full_image_hole
#print axioms disk_distance_lower_bound
end ClosedSimilarity.AxisReturn.ZeroAngle
