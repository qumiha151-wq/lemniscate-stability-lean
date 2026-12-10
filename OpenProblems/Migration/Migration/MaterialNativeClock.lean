import Migration.RestartGaugeMetric

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.MaterialClock
open Flow NativeGauge
variable {J : Set ℝ} (D : SmoothPeriodicImmersion J)

/-- Native time accumulated from a physical launch. In uniform coordinates
the radius is the actual length divided by the parameter period. -/
def elapsed (a t : ℝ) := ∫ r in a..t, (radius D r ^ 4)⁻¹

theorem elapsed_deriv (conn : OrdConnected J) {a t : ℝ} (ha : a∈J) (ht : t∈J) :
    HasDerivAt (elapsed D a) (radius D t ^ 4)⁻¹ t := by
  have cr : ContinuousOn (radius D) J := (joint_smooth_time_slice D.speed_joint_smooth 0).continuousOn
  have cg : ContinuousOn (fun r=>(radius D r ^ 4)⁻¹) J :=
    (cr.pow 4).inv₀ (fun r hr=>pow_ne_zero 4 (radius_pos D hr).ne')
  have meas:=cg.stronglyMeasurableAtFilter_nhdsWithin (μ:=volume) D.time_open.measurableSet t
  rw [nhdsWithin_eq_nhds.mpr (D.time_open.mem_nhds ht)] at meas
  exact intervalIntegral.integral_hasDerivAt_right
    ((cg.mono (conn.uIcc_subset ha ht)).intervalIntegrable) meas (cg.continuousAt (D.time_open.mem_nhds ht))

/-- Clocks on an arbitrary prescribed positive physical interval have an
actual inverse throughout the closed slab and the required rate in its interior. -/
theorem exists_inverse (conn : OrdConnected J) {a b : ℝ} (ha : a∈J) (hb : b∈J) (ab : a<b) :
    let h:=elapsed D a b
    0<h ∧ ∃ clock:ℝ→ℝ,Continuous clock ∧ clock 0=a ∧ clock h=b ∧
      (∀τ∈Icc 0 h, clock τ∈Icc a b ∧ elapsed D a (clock τ)=τ) ∧
      ∀τ∈Ioo 0 h,HasDerivAt clock (radius D (clock τ)^4) τ := by
  let T:=elapsed D a
  have inc : Icc a b⊆J := conn.out ha hb
  have ta : T a=0 := by simp [T,elapsed]
  have cont : ContinuousOn T (Icc a b) :=
    fun r hr=>(elapsed_deriv D conn ha (inc hr)).continuousAt.continuousWithinAt
  have mono : StrictMonoOn T (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) cont
    intro x hx
    have inJ:=inc (interior_subset hx)
    rw [show deriv T x=_ from (elapsed_deriv D conn ha inJ).deriv]
    exact inv_pos.mpr (pow_pos (radius_pos D inJ) _)
  have aa : a∈Icc a b:=⟨le_rfl,ab.le⟩
  have bb : b∈Icc a b:=⟨ab.le,le_rfl⟩
  have hh : 0<T b := ta ▸ mono aa bb ab
  let f : Icc a b→Icc 0 (T b) := fun r=>⟨T r,ta ▸ mono.monotoneOn aa r.property r.property.1,
    mono.monotoneOn r.property bb r.property.2⟩
  have onto : Function.Surjective f := by
    intro y
    have ys : y.val∈Icc (T a) (T b) := by simpa only [ta] using y.property
    obtain ⟨x,hx,eq⟩:=cont.surjOn_Icc aa bb ys
    exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
  let e:=StrictMono.orderIsoOfSurjective f
    (fun x y hxy=>mono x.property y.property hxy) onto
  let c:=fun τ:ℝ=>(e.symm (projIcc (0:ℝ) (T b) hh.le τ)).val
  have cc : Continuous c := continuous_subtype_val.comp
    (e.symm.toHomeomorph.continuous.comp continuous_projIcc)
  have bounds (τ:ℝ) : c τ∈Icc a b := Subtype.property _
  have val (τ:ℝ) (hτ:τ∈Icc 0 (T b)) : T (c τ)=τ := by
    have inv:=congrArg Subtype.val (e.apply_symm_apply (projIcc (0:ℝ) (T b) hh.le τ))
    change T (c τ)=(projIcc (0:ℝ) (T b) hh.le τ).val at inv
    exact inv.trans (congrArg Subtype.val (projIcc_of_mem hh.le hτ))
  refine ⟨hh,c,cc,mono.injOn (bounds 0) aa ((val 0 ⟨le_rfl,hh.le⟩).trans ta.symm),
    mono.injOn (bounds _) bb (val (T b) ⟨hh.le,le_rfl⟩),fun τ hτ=>⟨bounds τ,val τ hτ⟩,?_⟩
  intro τ hτ
  have inJ:=inc (bounds τ)
  have pos:=pow_pos (radius_pos D inJ) 4
  have inv : ∀ᶠ y in 𝓝 τ,T (c y)=y := by
    filter_upwards [isOpen_Ioo.mem_nhds hτ] with y hy
    exact val y (Ioo_subset_Icc_self hy)
  simpa only [inv_inv] using HasDerivAt.of_local_left_inverse cc.continuousAt
    (elapsed_deriv D conn ha inJ) (inv_ne_zero pos.ne') inv

end MigrationGeometry.RestartDuhamel.MaterialClock
#print axioms MigrationGeometry.RestartDuhamel.MaterialClock.exists_inverse
