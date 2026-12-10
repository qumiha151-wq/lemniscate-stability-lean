import LengthGrowth.ActualFlow.RadialActualForcing
import LengthGrowth.ActualFlow.RadialSmallChartEndpoint

noncomputable section
open Set Filter
open scoped Topology ContDiff
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener.Coefficients

theorem physical_slope_from_moment {m : ℝ} (hm : 0<m) (h : ℝ → ℝ) (sh : ContDiff ℝ ∞ h)
    (ph : Function.Periodic h period) (y : ℝ) :
    |h (y/m)|+|deriv (fun y=>1+h (y/m)) y| ≤ moment m 1 (complexify h) := by
  let g:=complexify h
  have sg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp sh
  have pg : Function.Periodic g period := fun x=>congrArg Complex.ofReal (ph x)
  have s0 := slice_has_all_moments hm sg pg 0
  have s1 := slice_has_all_moments hm sg pg 1
  have s : Summable (fun n=>weight (coverFreq m n)*‖coeff g n‖) := by simpa [hasMoment] using s1
  let a:=coeff g
  have repr : (fun y=>h (y/m))=radialHeight (coverFreq m) a := funext (fun x=>
    height_at_physical_angle g sg.continuous pg (by simpa [hasMoment] using s0) m x)
  obtain ⟨_,d,bound⟩ := slope_reconstruction (coverFreq m) a s
  have dd := (d y).const_add 1
  rw [←repr] at dd
  rw [dd.deriv,congrFun repr y]
  simpa only [moment,radialMass,pow_one] using bound y

/-- A slope-mass estimate on the open preceding window supplies both
material bounds at the putative endpoint of an initially small chart. -/
theorem forward_chart_from_moment (D : ForwardImmersion) {T m : ℝ} (ht : 0<T) (hm : 0<m)
    (R : ℝ → ℝ) (cr : ContinuousAt R T) (pr : 0<R T)
    (graphs : ∀ᶠ t in 𝓝[<] T, ∃h θ:ℝ→ℝ,ContDiff ℝ ∞ h ∧ Function.Periodic h period ∧ ContDiff ℝ ∞ θ ∧
      (∀u,0≤deriv θ u) ∧ (∀u,θ (u+D.period)=θ u+period*m) ∧
      moment m 1 (complexify h)≤basinRadius ∧
      D.position t=materialPolarPosition (R t) (fun y=>1+h (y/m)) θ) :
    ∃U:Set ℝ,IsOpen U ∧ T∈U ∧ U⊆Ioi 0 ∧ Nonempty (MaterialPolarChart U D.period (period*m) D.position) := by
  apply forward_chart_from_small_material_graphs D ht (mul_pos period_pos hm) R cr pr
  filter_upwards [graphs] with t old
  obtain ⟨h,θ,sh,ph,sθ,incr,drift,small,rep⟩ := old
  refine ⟨_,θ,contDiff_const.add (sh.comp (contDiff_id.div_const m)),sθ,incr,drift,?_,rep⟩
  intro u
  have est := (physical_slope_from_moment hm h sh ph (θ u)).trans small
  rw [add_sub_cancel_left]
  exact est.trans (by norm_num [basinRadius])

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.forward_chart_from_moment
