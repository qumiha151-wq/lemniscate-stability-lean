import Migration.MaterialNativeClock

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace MigrationGeometry.RestartDuhamel.OneSided.Clock

def elapsed (R:ℝ→ℝ) (a t:ℝ) := ∫ r in a..t, (R r ^ 4)⁻¹

theorem elapsed_deriv (R:ℝ→ℝ) (cR:Continuous R) (pos:∀r,0<R r) (a t:ℝ) :
    HasDerivAt (elapsed R a) (R t ^ 4)⁻¹ t := by
  have cg:Continuous (fun r=>(R r^4)⁻¹):=(cR.pow 4).inv₀ (fun r=>pow_ne_zero 4 (pos r).ne')
  exact intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable ..)
    (cg.stronglyMeasurable.stronglyMeasurableAtFilter ..) cg.continuousAt

/-- In native time, a continuous positive metric is sufficient at the two
endpoints. The inverse clock has the physical rate in the open interval. -/
theorem exists_inverse (R:ℝ→ℝ) (cR:Continuous R) (pos:∀r,0<R r) {a b:ℝ} (ab:a<b) :
    let h:=elapsed R a b
    0<h ∧ ∃clock:ℝ→ℝ,Continuous clock ∧ clock 0=a ∧ clock h=b ∧
      (∀τ∈Icc 0 h,clock τ∈Icc a b ∧ elapsed R a (clock τ)=τ) ∧
      ∀τ∈Ioo 0 h,HasDerivAt clock (R (clock τ)^4) τ := by
  let T:=elapsed R a
  have ta : T a=0 := by simp [T,elapsed]
  have cont : ContinuousOn T (Icc a b) :=
    fun r _=>(elapsed_deriv R cR pos a r).continuousAt.continuousWithinAt
  have mono : StrictMonoOn T (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) cont
    intro x _
    rw [show deriv T x=_ from (elapsed_deriv R cR pos a x).deriv]
    exact inv_pos.mpr (pow_pos (pos _) _)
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
  have pos4:=pow_pos (pos (c τ)) 4
  have inv : ∀ᶠ y in 𝓝 τ,T (c y)=y := by
    filter_upwards [isOpen_Ioo.mem_nhds hτ] with y hy
    exact val y (Ioo_subset_Icc_self hy)
  simpa only [inv_inv] using HasDerivAt.of_local_left_inverse cc.continuousAt
    (elapsed_deriv R cR pos a (c τ)) (inv_ne_zero pos4.ne') inv

end MigrationGeometry.RestartDuhamel.OneSided.Clock
#print axioms MigrationGeometry.RestartDuhamel.OneSided.Clock.exists_inverse