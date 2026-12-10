import LengthGrowth.ActualFlow.RadialTraceTrapping
import LengthGrowth.ActualFlow.RadialPhysicalChartEquation
import LengthGrowth.ActualFlow.RadialMomentMargin

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener.Coefficients

/-- A finite smooth material chart before a candidate first singular time.
All Fourier bounds at positive times will be inferred from the initial
profile. The normal-velocity equation is imposed on the physical immersion. -/
structure FiniteMaterialChart (D:ForwardImmersion) (m:ℝ) (R τ:ℝ→ℝ) (h₀:ℝ→ℝ) (t:ℝ) where
  I : Set ℝ
  io : IsOpen I
  sub : I⊆Ioi 0
  end_mem : t∈I
  chart : MaterialPolarChart I D.period (period*m) D.position
  J : Set ℝ
  jo : IsOpen J
  end_pos : 0<τ t
  native_slab : Ioc 0 (τ t)⊆J
  reached : ∀s∈Ioo 0 (τ t),∃w∈I,τ w=s
  h : ℝ→ℝ→ℝ
  smooth : ContDiffOn ℝ ∞ (Function.uncurry h) (J ×ˢ (univ:Set ℝ))
  per : ∀s∈J,Function.Periodic (h s) period
  positive : ∀s∈J,∀x,0<1+h s x
  initial_smooth : ContDiff ℝ ∞ (h 0)
  initial_periodic : Function.Periodic (h 0) period
  continuous_field : ContinuousOn (Function.uncurry h) (Icc 0 (τ t) ×ˢ (univ:Set ℝ))
  continuous_third : ContinuousOn (fun z:ℝ×ℝ=>iteratedDeriv 3 (h z.1) z.2) (Icc 0 (τ t) ×ˢ (univ:Set ℝ))
  initial : h 0=h₀
  radial : ∀w∈I,∀y,chart.radius w y=R w*(1+h (τ w) (y/m))

theorem trapped_finite_material_chart (D:ForwardImmersion) (flow:D.IsNormalFEF) {m:ℝ} (hm:0<m)
    {R τ:ℝ→ℝ} (positiveR:∀w,0<w→0<R w) (dτ:∀w,0<w→HasDerivAt τ (1/R w^4) w)
    (dR:∀w,0<w→HasDerivAt R (1/(2*R w^3)) w) {h₀:ℝ→ℝ}
    (initial:moment m 1 (complexify h₀)<basinRadius) {t:ℝ} (H:FiniteMaterialChart D m R τ h₀ t) :
    moment m 1 (complexify (H.h (τ t)))≤moment m 1 (complexify h₀) := by
  have eqn s (z:s∈Ioo 0 (τ t)) x (_:x∈Icc 0 period) : HasDerivAt (fun v=>H.h v x)
      (radialRhs (realJet m (H.h s) 0 x) (realJet m (H.h s) 1 x) (realJet m (H.h s) 2 x)
        (realJet m (H.h s) 3 x) (realJet m (H.h s) 4 x)) s := by
    have zs:=H.native_slab ⟨z.1,z.2.le⟩
    obtain ⟨w,hw,eq⟩:=H.reached s z
    subst s
    have wp:=H.sub hw
    apply local_radial_equation hm H.h R τ (positiveR w wp) (H.positive _ zs) (dτ w wp) (dR w wp)
      (joint_smooth_space_slice H.smooth zs) _ (material_radius_motion D flow H.io H.sub hm H.chart H.h R τ H.radial hw)
    intro y
    exact ((joint_smooth_time_slice H.smooth y).contDiffAt (H.jo.mem_nhds zs)).differentiableAt (by simp)
  have small : moment m 1 (complexify (H.h 0))<basinRadius := by simpa only [H.initial] using initial
  have trace := initial_slope_trace_from_three_jets H.end_pos hm H.h H.continuous_field H.continuous_third
    (by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl|positive
      · exact H.initial_smooth
      · exact joint_smooth_space_slice H.smooth (H.native_slab ⟨positive,hs.2⟩))
    (by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl|positive
      · exact H.initial_periodic
      · exact H.per _ (H.native_slab ⟨positive,hs.2⟩))
  have est := trapped_from_initial_trace H.end_pos hm H.jo H.native_slab H.h H.smooth H.per H.positive eqn trace small
  simpa only [H.initial] using est

/-- If a first chart breakdown is approached by actual finite charts on
the same initial small profile, it still admits an open polar window.
There is no assumption on a positive-time Fourier norm or on a material
lower bound before the endpoint. -/
theorem first_chart_loss_excluded (D:ForwardImmersion) (flow:D.IsNormalFEF) {T m:ℝ} (ht:0<T) (hm:0<m)
    (R τ:ℝ→ℝ) (cr:ContinuousAt R T) (positiveR:∀w,0<w→0<R w) (dτ:∀w,0<w→HasDerivAt τ (1/R w^4) w)
    (dR:∀w,0<w→HasDerivAt R (1/(2*R w^3)) w) (h₀:ℝ→ℝ)
    (initial:moment m 1 (complexify h₀)<basinRadius)
    (prior:∀ᶠ t in 𝓝[<] T, Nonempty (FiniteMaterialChart D m R τ h₀ t)) :
    ∃U:Set ℝ,IsOpen U ∧ T∈U ∧ U⊆Ioi 0 ∧ Nonempty (MaterialPolarChart U D.period (period*m) D.position) := by
  apply forward_chart_from_moment D ht hm R cr (positiveR T ht)
  filter_upwards [prior] with t data
  obtain ⟨H⟩:=data
  have τt:=H.native_slab (show τ t∈Ioc 0 (τ t) from ⟨H.end_pos,le_rfl⟩)
  refine ⟨H.h (τ t),H.chart.angle t,joint_smooth_space_slice H.smooth τt,H.per _ τt,
    joint_smooth_space_slice H.chart.smooth_angle H.end_mem,
    fun u=>(H.chart.orientation t H.end_mem u).le,H.chart.drift t H.end_mem,
    (trapped_finite_material_chart D flow hm positiveR dτ dR initial H).trans initial.le,?_⟩
  funext u
  have eq:=H.chart.radial_position t H.end_mem (H.chart.angle t u)
  rw [H.chart.left_inverse t H.end_mem,H.radial t H.end_mem] at eq
  simpa only [materialPolarPosition,scalePosition,polarPosition,Complex.real_smul,Complex.ofReal_mul,mul_assoc] using eq

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.first_chart_loss_excluded
