import Migration.MaterialInteriorOrbit

noncomputable section
open Set
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.OneSided
open Flow

/-- A material family smooth up to its time endpoints. Values outside the
closed interval play no role in the hypotheses. -/
structure ClosedMaterial (a b : ℝ) where
  period : ℝ
  period_pos : 0<period
  position : ℝ→ℝ→ℂ
  smooth : ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>position z.1 z.2) (Icc a b ×ˢ (univ:Set ℝ))
  periodic : ∀t∈Icc a b,Function.Periodic (position t) period
  immersion : ∀t∈Icc a b,∀x,deriv (position t) x≠0

def foldTime (a b u:ℝ) := a+(b-a)*((1-Real.cos u)/2)

theorem fold_range {a b : ℝ} (ab:a≤b) (u:ℝ) : foldTime a b u∈Icc a b := by
  have c₀:=Real.neg_one_le_cos u
  have c₁:=Real.cos_le_one u
  unfold foldTime
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr c₁),
    mul_nonneg (sub_nonneg.mpr ab) (show 0≤1+Real.cos u by linarith)]

theorem fold_start (a b:ℝ) : foldTime a b 0=a := by simp [foldTime]
theorem fold_end (a b:ℝ) : foldTime a b Real.pi=b := by simp [foldTime]

theorem fold_smooth (a b : ℝ) : ContDiff ℝ ∞ (foldTime a b) :=
  contDiff_const.add (contDiff_const.mul ((contDiff_const.sub Real.contDiff_cos).div_const 2))

theorem fold_deriv (a b u : ℝ) :
    HasDerivAt (foldTime a b) ((b-a)*Real.sin u/2) u := by
  have d:=((((Real.hasDerivAt_cos u).const_sub 1).div_const 2).const_mul (b-a)).const_add a
  exact d.congr_deriv (by ring)

theorem fold_mono {a b:ℝ} (ab:a<b) : StrictMonoOn (foldTime a b) (Icc 0 Real.pi) := by
  intro x hx y hy hxy
  have lt:=Real.strictAntiOn_cos hx hy hxy
  dsimp [foldTime]
  nlinarith [mul_pos (sub_pos.mpr ab) (sub_pos.mpr lt)]

theorem fold_interior {a b u:ℝ} (ab:a<b) (hu:u∈Ioo 0 Real.pi) :
    foldTime a b u∈Ioo a b := by
  have lo:=(fold_mono ab) ⟨le_rfl,Real.pi_pos.le⟩ (Ioo_subset_Icc_self hu) hu.1
  have hi:=(fold_mono ab) (Ioo_subset_Icc_self hu) ⟨Real.pi_pos.le,le_rfl⟩ hu.2
  rw [fold_start] at lo
  rw [fold_end] at hi
  exact ⟨lo,hi⟩

/-- The time fold produces a smooth immersion on the full real line simply
by composition with a smooth map taking values in the closed time domain. -/
def folded {a b:ℝ} (D:ClosedMaterial a b) (ab:a≤b) : SmoothPeriodicImmersion (univ:Set ℝ) where
  time_open:=isOpen_univ
  period:=D.period
  period_pos:=D.period_pos
  position:=fun u=>D.position (foldTime a b u)
  joint_smooth:=D.smooth.comp (((fold_smooth a b).comp contDiff_fst).contDiffOn.prodMk
    contDiffOn_snd) (fun z _=>⟨fold_range ab z.1,mem_univ _⟩)
  periodic:=fun u _=>D.periodic _ (fold_range ab u)
  immersion:=fun u _=>D.immersion _ (fold_range ab u)

def ClosedMaterial.Elastic {a b:ℝ} (D:ClosedMaterial a b) : Prop :=
  ∀t∈Ioo a b,∀x,inner ℝ (deriv (fun r=>D.position r x) t) (normal (D.position t) x)=
    -force (D.position t) x

theorem folded_velocity {a b:ℝ} (D:ClosedMaterial a b) (ab:a<b) {u:ℝ} (hu:u∈Ioo 0 Real.pi)
    (x:ℝ) : (folded D ab.le).velocity u x=
      ((b-a)*Real.sin u/2) • deriv (fun r=>D.position r x) (foldTime a b u) := by
  have ht:=fold_interior ab hu
  have ds:=joint_smooth_time_slice D.smooth x
  have d: DifferentiableAt ℝ (fun r=>D.position r x) (foldTime a b u) :=
    (ds.differentiableOn (by simp) _ (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
  exact (d.hasDerivAt.scomp u (fold_deriv a b u)).deriv

/-- The normal force is multiplied by precisely the derivative of physical
time on the open monotone branch. -/
theorem folded_force {a b:ℝ} (D:ClosedMaterial a b) (ab:a<b) (flow:D.Elastic)
    {u:ℝ} (hu:u∈Ioo 0 Real.pi) (x:ℝ) :
    (folded D ab.le).frameNormal u x=
      ((b-a)*Real.sin u/2)*(-force ((folded D ab.le).position u) x) := by
  unfold SmoothPeriodicImmersion.frameNormal
  rw [folded_velocity D ab hu x,real_inner_smul_left]
  exact congrArg ((b-a)*Real.sin u/2*·) (flow _ (fold_interior ab hu) x)

end MigrationGeometry.RestartDuhamel.OneSided
#print axioms MigrationGeometry.RestartDuhamel.OneSided.folded_force
