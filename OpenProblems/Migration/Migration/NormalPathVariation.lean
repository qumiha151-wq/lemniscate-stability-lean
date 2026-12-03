import Migration.NormalPathHeight
import Migration.LocalizedFirstVariation
import Migration.NearRoundDrift

noncomputable section
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.HeightDeficit

def depthSquareSlope (c z : ℝ) := 2*max 0 z/(1+c*max 0 z)^3

theorem depthSquareSlope_continuous {c : ℝ} (hc : 0≤c) :
    Continuous (depthSquareSlope c) := by
  have m : Continuous (fun z : ℝ=>max 0 z) := continuous_const.max continuous_id
  exact (m.const_mul 2).div ((continuous_const.add (m.const_mul c)).pow 3)
    (fun z => pow_ne_zero _ (ne_of_gt (show 0<1+c*max 0 z by positivity)))

theorem depthSquare_hasDerivAt {c : ℝ} (hc : 0≤c) (z : ℝ) :
    HasDerivAt (fun y=>(cappedDepth c y)^2) (depthSquareSlope c z) z := by
  let d := depthSquareSlope c
  have cd : Continuous d := depthSquareSlope_continuous hc
  have primitive (y : ℝ) : (∫ v in (0:ℝ)..y,d v)=(cappedDepth c y)^2 := by
    rcases le_total 0 y with py|ny
    · let g := fun v : ℝ=>(v/(1+c*v))^2
      have pg (v : ℝ) (hv : v∈Icc 0 y) : 0<1+c*v := by
        have := hv.1; positivity
      have cg : ContinuousOn g (Icc 0 y) :=
        (continuousOn_id.div (continuousOn_const.add (continuousOn_id.const_mul c))
          (fun v hv=>(pg v hv).ne')).pow 2
      have dg (v : ℝ) (hv : v∈Ioo 0 y) : HasDerivAt g (d v) v := by
        have pv:=pg v ⟨hv.1.le,hv.2.le⟩
        have denom:HasDerivAt (fun x : ℝ=>1+c*x) c v := by
          simpa using (((hasDerivAt_id v).const_mul c).const_add 1)
        apply (((hasDerivAt_id v).div denom pv.ne').pow 2).congr_deriv
        dsimp [d,depthSquareSlope]
        rw [max_eq_right hv.1.le]
        field_simp
        ring
      have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le py cg dg (cd.intervalIntegrable ..)
      simpa [g,cappedDepth,max_eq_right py] using e
    · have e : (∫ v in y..(0:ℝ), d v)=∫ _ in y..(0:ℝ),(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le ny] at hv
        simp [d,depthSquareSlope,max_eq_left hv.2]
      rw [intervalIntegral.integral_symm,e]
      simp [cappedDepth,max_eq_left ny]
  rw [show (fun y=>(cappedDepth c y)^2)=(fun y=>∫v in (0:ℝ)..y,d v) from
    funext fun y=>(primitive y).symm]
  exact intervalIntegral.integral_hasDerivAt_right (cd.intervalIntegrable ..)
    (cd.stronglyMeasurableAtFilter _ _) cd.continuousAt

theorem capped_height_weight_C1 {c : ℝ} (hc : 0≤c) (h : ℝ) :
    ContDiff ℝ 1 (fun y=>(cappedDepth c (h-y))^2) := by
  have d : ContDiff ℝ 1 (fun y=>(cappedDepth c y)^2) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun y=>(depthSquare_hasDerivAt hc y).differentiableAt,?_⟩
    rw [show deriv (fun y=>(cappedDepth c y)^2)=depthSquareSlope c from
      funext fun y=>(depthSquare_hasDerivAt hc y).deriv]
    exact depthSquareSlope_continuous hc
  exact d.comp (contDiff_const.sub contDiff_id)

end MigrationGeometry.HeightDeficit

namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
open MigrationGeometry.HeightDeficit
variable {I : Set ℝ} (C : SmoothPeriodicImmersion I)

/-- Signed scalar normal velocity on a deformation through immersions. -/
def IsNormalPath (U : ℝ → ℝ → ℝ) : Prop :=
  ∀t∈I, ∀u, HasDerivAt (fun z=>C.position z u) (U t u • normal (C.position t) u) t

theorem speed_normalPath_hasDerivAt {U : ℝ → ℝ → ℝ} (path : C.IsNormalPath U)
    {t : ℝ} (ht : t∈I) (u : ℝ) :
    HasDerivAt (fun v=>speed (C.position v) u)
      (-(curvature (C.position t) u*U t u)*speed (C.position t) u) t := by
  have hv (x : ℝ) : C.velocity t x=U t x • normal (C.position t) x :=
    (C.position_time_hasDerivAt ht x).unique (path t ht x)
  have hg:=C.speed_time_hasDerivAt ht u
  rw [C.speed_mul_velocityGradientTangent ht u] at hg
  have hz : (fun v=>inner ℝ (tangent (C.position t) v) (C.velocity t v))=fun _=>0 := by
    funext v
    rw [hv,real_inner_smul_right,tangent_normal_orthogonal,mul_zero]
  have hd:= (tangent_hasDerivAt (C.position_slice_smooth ht) (C.immersion t ht) u).inner ℝ
    ((C.velocity_slice_smooth ht).differentiable (by simp) u).hasDerivAt
  rw [hz] at hd
  have e:=hd.unique (hasDerivAt_const u (0:ℝ))
  rw [←Complex.real_smul,real_inner_smul_left,hv,real_inner_smul_right,real_inner_self_eq_norm_sq,
    normal_unit (C.immersion t ht)] at e
  apply hg.congr_deriv
  rw [real_inner_comm]
  nlinarith

def normalCutoffRate (H : ℂ →L[ℝ] ℝ) (p dp : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (t : ℝ) :=
  ∫u in (0:ℝ)..C.period,(dp (H (C.position t u))*H (normal (C.position t) u) -
    curvature (C.position t) u*p (H (C.position t u)))*U t u*speed (C.position t) u

private theorem normalRateDensity_cont {U : ℝ → ℝ → ℝ}
    (cu : ContinuousOn (fun z : ℝ×ℝ=>U z.1 z.2) (I ×ˢ (univ : Set ℝ)))
    (H : ℂ →L[ℝ] ℝ) {p dp : ℝ → ℝ} (cp : Continuous p) (cd : Continuous dp) :
    ContinuousOn (fun z : ℝ×ℝ=>(dp (H (C.position z.1 z.2))*H (normal (C.position z.1) z.2) -
      curvature (C.position z.1) z.2*p (H (C.position z.1 z.2)))*U z.1 z.2*speed (C.position z.1) z.2)
      (I ×ˢ (univ : Set ℝ)) := by
  have h:=H.continuous.comp_continuousOn C.joint_smooth.continuousOn
  have n:=H.continuous.comp_continuousOn C.normal_joint_smooth.continuousOn
  exact ((((cd.comp_continuousOn h).mul n).sub
    (C.curvature_joint_smooth.continuousOn.mul (cp.comp_continuousOn h))).mul cu).mul
    C.speed_joint_smooth.continuousOn

theorem cutoffMass_normalPath_hasDerivAt {U : ℝ → ℝ → ℝ} (path : C.IsNormalPath U)
    (cu : ContinuousOn (fun z : ℝ×ℝ=>U z.1 z.2) (I ×ˢ (univ : Set ℝ)))
    (H : ℂ →L[ℝ] ℝ) (p dp : ℝ → ℝ) (der : ∀x, HasDerivAt p (dp x) x)
    (cd : Continuous dp) {t : ℝ} (ht : t∈I) :
    HasDerivAt (C.cutoffMass H p) (C.normalCutoffRate H p dp U t) t := by
  have cp:=continuous_iff_continuousAt.mpr fun x=>(der x).continuousAt
  have h:=H.continuous.comp_continuousOn C.joint_smooth.continuousOn
  have sub : I ×ˢ uIcc 0 C.period ⊆ I ×ˢ (univ : Set ℝ) := fun z hz=>⟨hz.1,mem_univ _⟩
  apply hasDerivAt_intervalIntegral_of_continuousOn (a:=0) (b:=C.period)
    (F:=fun v u=>p (H (C.position v u))*speed (C.position v) u)
    (D:=fun v u=>(dp (H (C.position v u))*H (normal (C.position v) u) -
      curvature (C.position v) u*p (H (C.position v u)))*U v u*speed (C.position v) u) C.time_open
  · exact ((cp.comp_continuousOn h).mul C.speed_joint_smooth.continuousOn).mono sub
  · exact (C.normalRateDensity_cont cu H cp cd).mono sub
  · intro v hv u _
    have dH:=H.hasFDerivAt.comp_hasDerivAt v (path v hv u)
    apply (((der _).comp v dH).mul (C.speed_normalPath_hasDerivAt path hv u)).congr_deriv
    simp only [map_smul,smul_eq_mul,Function.comp_apply]
    ring
  · exact ht

/-- The normal length of any curvature-controlled deformation bounds the actual
terminal mass below its initial supporting height. The arclength measures in
the terminal mass and in every speed norm are the measures of the immersions. -/
theorem cappedMass_le_normalPathLength {U : ℝ → ℝ → ℝ} (path : C.IsNormalPath U)
    (cu : ContinuousOn (fun z : ℝ×ℝ=>U z.1 z.2) (I ×ˢ (univ : Set ℝ)))
    (H : ℂ →L[ℝ] ℝ) (hH : ‖H‖≤1) {c h T : ℝ} (hc : 0≤c) (tp : 0<T)
    (slab : Icc 0 T ⊆ I) (initial : ∀u∈Icc 0 C.period, h≤H (C.position 0 u))
    (cap : ∀t∈Icc 0 T,∀u∈Icc 0 C.period,|curvature (C.position t) u|≤2*c) :
    Real.sqrt (∫u in (0:ℝ)..C.period,(cappedDepth c (h-H (C.position T u)))^2*speed (C.position T) u) ≤
      ∫t in (0:ℝ)..T,Real.sqrt (∫u in (0:ℝ)..C.period,(U t u)^2*speed (C.position t) u) := by
  let p := fun y : ℝ=>(cappedDepth c (h-y))^2
  let dp := fun y : ℝ=> -depthSquareSlope c (h-y)
  let S := fun t : ℝ=>Real.sqrt (∫u in (0:ℝ)..C.period,(U t u)^2*speed (C.position t) u)
  have der (x : ℝ) : HasDerivAt p (dp x) x := by
    apply ((depthSquare_hasDerivAt hc (h-x)).comp x ((hasDerivAt_const x h).sub (hasDerivAt_id x))).congr_deriv
    dsimp [dp]; ring
  have cp:=continuous_iff_continuousAt.mpr fun x=>(der x).continuousAt
  have cd : Continuous dp := ((depthSquareSlope_continuous hc).comp (continuous_const.sub continuous_id)).neg
  have sub : Icc 0 T ×ˢ uIcc 0 C.period ⊆ I ×ˢ (univ : Set ℝ) := fun z hz=>⟨slab hz.1,mem_univ _⟩
  have dm (t : ℝ) (ht : t∈I) := C.cutoffMass_normalPath_hasDerivAt path cu H p dp der cd ht
  apply mass_of_normal_length (M:=C.cutoffMass H p) (rate:=C.normalCutoffRate H p dp U) (S:=S) tp
  · exact fun t ht=>(dm t (slab ht)).continuousAt.continuousWithinAt
  · exact continuousOn_intervalIntegral_on_closed_slab
      ((C.normalRateDensity_cont cu H cp cd).mono sub)
  · exact (continuousOn_intervalIntegral_on_closed_slab
      (((cu.pow 2).mul C.speed_joint_smooth.continuousOn).mono sub)).sqrt
  · intro t ht
    exact intervalIntegral.integral_nonneg_of_forall C.period_pos.le
      (fun u => mul_nonneg (sq_nonneg _) (speed_pos (C.immersion t (slab ht)) u).le)
  · exact fun t _=>Real.sqrt_nonneg _
  · unfold cutoffMass
    calc _ = ∫ _ in (0:ℝ)..C.period,(0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le C.period_pos.le] at hu
          simp [p,cappedDepth,max_eq_left (sub_nonpos.mpr (initial u hu))]
         _ = _ := by simp
  · exact fun t ht=>dm t (slab ⟨ht.1.le,ht.2.le⟩)
  · intro t ht
    have it:=slab ht
    let Y:=fun u=>H (C.position t u)
    let N:=fun u=>H (normal (C.position t) u)
    let k:=curvature (C.position t)
    let g:=speed (C.position t)
    let f:=fun u=>cappedDepth c (h-Y u)
    let b:=fun u=>dp (Y u)*N u - k u*p (Y u)
    have cy : Continuous Y := H.continuous.comp (C.position_slice_smooth it).continuous
    have cn : Continuous N := H.continuous.comp (normal_smooth (C.position_slice_smooth it) (C.immersion t it)).continuous
    have ck : Continuous k := (curvature_smooth (C.position_slice_smooth it) (C.immersion t it)).continuous
    have cg : Continuous g := (speed_smooth (C.position_slice_smooth it) (C.immersion t it)).continuous
    have gp (u : ℝ) : 0≤g u := (speed_pos (C.immersion t it) u).le
    have cU : Continuous (U t) := continuousOn_univ.mp
      (cu.comp (continuous_const.prodMk continuous_id).continuousOn (fun u _=>⟨it,mem_univ u⟩))
    have cz : Continuous (fun u=>max 0 (h-Y u)) := continuous_const.max (continuous_const.sub cy)
    have cf : Continuous f := cz.div (continuous_const.add (cz.const_mul c))
      (fun u=>ne_of_gt (show 0<1+c*max 0 (h-Y u) by positivity))
    have cb : Continuous b := ((cd.comp cy).mul cn).sub (ck.mul (cp.comp cy))
    have fn (u : ℝ) : 0≤f u := div_nonneg (le_max_left _ _) (by positivity)
    have budget (u : ℝ) (hu : u∈Icc 0 C.period) : |b u|≤2*f u := by
      have hn : |N u|≤1 := by
        have a:=H.le_opNorm (normal (C.position t) u)
        rw [Real.norm_eq_abs,normal_unit (C.immersion t it),mul_one] at a
        exact a.trans hH
      change abs (-depthSquareSlope c (h-Y u)*N u-k u*(f u)^2)≤2*f u
      rw [show -depthSquareSlope c (h-Y u)*N u-k u*(f u)^2=
        -(depthSquareSlope c (h-Y u)*N u+k u*(f u)^2) by ring,abs_neg]
      exact normal_density_budget hc (cap t ht u hu) hn
    have point (u : ℝ) (hu : u∈Icc 0 C.period) :
        b u*U t u*g u ≤ 2*(|f u| * |U t u| * g u) := by
      have m:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (budget u hu) (abs_nonneg (U t u))) (gp u)
      have a:=le_abs_self (b u*U t u*g u)
      rw [abs_mul,abs_mul,abs_of_nonneg (gp u)] at a
      rw [abs_of_nonneg (fn u)]
      linarith only [m,a]
    have iq:=intervalIntegral.integral_mono_on (μ:=volume) C.period_pos.le
      (((cb.mul cU).mul cg).intervalIntegrable ..)
      ((((cf.abs.mul cU.abs).mul cg).const_mul 2).intervalIntegrable ..) point
    rw [intervalIntegral.integral_const_mul] at iq
    have cs:=weighted_abs_force C.period_pos.le cf cU cg gp
    change (∫u in (0:ℝ)..C.period,b u*U t u*g u)≤2*Real.sqrt (∫u in (0:ℝ)..C.period,(f u)^2*g u)*
      Real.sqrt (∫u in (0:ℝ)..C.period,(U t u)^2*g u)
    rw [mul_assoc]
    exact iq.trans (mul_le_mul_of_nonneg_left cs (by norm_num))

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.HeightDeficit.depthSquare_hasDerivAt
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.cutoffMass_normalPath_hasDerivAt
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.cappedMass_le_normalPathLength
