import Migration.NormalPathVariation
import Migration.SublevelMaterialCurve

/-! A normal deformation of controlled curvature and length preserves a
strict separating line from an earlier immersion below the reference gap. -/
noncomputable section
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
open MigrationGeometry.HeightDeficit
variable {I : Set ℝ} (C : SmoothPeriodicImmersion I)

private theorem terminal_period_room (b : LowBending.ClosedFrenetCurve)
    (cap : ∀s, |b.curvature s| ≤ 71/100) : 34/100 ≤ b.period := by
  have q (s : ℝ) : (b.curvature s)^2 ≤ 1 := by
    have h:=abs_le.mp (cap s)
    nlinarith [mul_nonneg (by linarith only [h.1] : 0≤1+b.curvature s)
      (by linarith only [h.2] : 0≤1-b.curvature s)]
  have e:=intervalIntegral.integral_mono_on (μ:=volume) b.period_pos.le
    ((b.curvature_continuous.pow 2).intervalIntegrable ..)
    (intervalIntegrable_const (c:=(1:ℝ))) (fun s _=>q s)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] at e
  have upper : b.energy≤b.period/2 := by
    unfold LowBending.ClosedFrenetCurve.energy
    exact div_le_div_of_nonneg_right e (by norm_num)
  have lower:=b.sharp_energy_length
  by_contra! small
  have p:=b.period_pos
  have m:=mul_le_mul_of_nonneg_right upper p.le
  have sq:=mul_self_lt_mul_self p.le small
  nlinarith only [m,lower,sq,Real.pi_gt_three,sq_nonneg (Real.pi-3)]

/-- Every material label of the terminal immersion is strictly separated
from every point of the earlier curve. No period lower bound is assumed. -/
theorem normalPath_terminal_line {α : Type*} (earlier : α→ℂ)
    {U : ℝ→ℝ→ℝ} (path : C.IsNormalPath U)
    (cu : ContinuousOn (fun z : ℝ×ℝ=>U z.1 z.2) (I ×ˢ (univ : Set ℝ)))
    (H : ℂ→L[ℝ]ℝ) (hH : ‖H‖≤1) {level T : ℝ} (tp : 0<T) (slab : Icc 0 T⊆I)
    (early : ∀i,H (earlier i)≤level)
    (reference : ∀u∈Icc 0 C.period,level+108/10000≤H (C.position 0 u))
    (cap : ∀t∈Icc 0 T,∀u∈Icc 0 C.period,|curvature (C.position t) u|≤71/100)
    (length : (∫t in (0:ℝ)..T,Real.sqrt (∫u in (0:ℝ)..C.period,(U t u)^2*speed (C.position t) u))
        ≤455/100000) :
    ∃ line : ℝ,(∀i,H (earlier i)<line) ∧ ∀u,line<H (C.position T u) := by
  let h := level+108/10000
  let c : ℝ := (71/100)/2
  have hc : 0≤c := by norm_num [c]
  have atT : T∈Icc 0 T := ⟨tp.le,le_rfl⟩
  let p:=C.materialSlice (slab atT)
  let b:=p.bendingCurve
  have hs : Real.sqrt (∫u in (0:ℝ)..C.period,(cappedDepth c (h-H (C.position T u)))^2*
      speed (C.position T) u) ≤455/100000 := by
    apply (C.cappedMass_le_normalPathLength path cu H hH hc tp slab reference ?_).trans length
    intro t ht u hu
    rw [show 2*c=71/100 by norm_num [c]]
    exact cap t ht u hu
  let f:=fun u=>(cappedDepth c (h-H (p.position u)))^2
  have cf : Continuous f := (capped_height_weight_C1 hc h).continuous.comp
    (H.continuous.comp p.smooth.continuous)
  have mass : (∫s in (0:ℝ)..b.period,(cappedDepth c (h-H (b.curve s)))^2)≤(455/100000)^2 := by
    change (∫s in (0:ℝ)..p.length,f (p.arclengthInverse s))≤_
    rw [p.integral_comp_inverse cf]
    have nn : 0≤∫u in (0:ℝ)..p.period,f u*speed p.position u :=
      intervalIntegral.integral_nonneg_of_forall p.period_pos.le
        (fun u=>mul_nonneg (sq_nonneg _) (speed_pos p.regular u).le)
    change Real.sqrt (∫u in (0:ℝ)..p.period,f u*speed p.position u)≤455/100000 at hs
    rw [←Real.sq_sqrt nn]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  have bound (s : ℝ) : |b.curvature s|≤71/100 := by
    let u:=p.arclengthInverse s
    have per:=curvature_periodic p.smooth p.regular p.periodic
    obtain ⟨v,hv,eq⟩:=per.exists_mem_Ico₀ p.period_pos u
    change |curvature p.position u|≤71/100
    rw [eq]
    exact cap T atT v ⟨hv.1,hv.2.le⟩
  let Y := fun s=>H (b.curve s)
  let v := fun s=>H (b.tangent s)
  let w := fun s=>H ((b.curvature s:ℂ)*(Complex.I*b.tangent s))
  have dy (s : ℝ) : HasDerivAt Y (v s) s := H.hasFDerivAt.comp_hasDerivAt s (b.curve_deriv s)
  have dv (s : ℝ) : HasDerivAt v (w s) s := H.hasFDerivAt.comp_hasDerivAt s (b.tangent_deriv s)
  have capw (s : ℝ) : |w s|≤71/100 := by
    have n:=H.le_opNorm ((b.curvature s:ℂ)*(Complex.I*b.tangent s))
    rw [Real.norm_eq_abs,norm_mul,norm_mul,Complex.norm_I,b.tangent_unit,one_mul,mul_one,
      Complex.norm_real,Real.norm_eq_abs] at n
    exact n.trans ((mul_le_mul_of_nonneg_right hH (abs_nonneg _)).trans (by simpa using bound s))
  have per : Function.Periodic Y b.period := fun s=>congrArg H (b.curve_periodic s)
  obtain ⟨line,below,above⟩:=true_height_separates (fun i=>H (earlier i)) early dy dv per
    (terminal_period_room b bound) capw mass
  refine ⟨line,below,?_⟩
  intro u
  have a:=above (p.arclength u)
  change line<H (p.position (p.arclengthInverse (p.arclength u))) at a
  rwa [p.arclength_inverse_right] at a

/-- Specialization to two time slices of one actual smooth family. The path
endpoint may use another parametrization covering the entire later image. -/
theorem normalPath_separates_timeSlices {J : Set ℝ} (X : SmoothPeriodicImmersion J)
    {t₀ t₁ : J} {U : ℝ→ℝ→ℝ} (path : C.IsNormalPath U)
    (cu : ContinuousOn (fun z : ℝ×ℝ=>U z.1 z.2) (I ×ˢ (univ : Set ℝ)))
    (H : ℂ→L[ℝ]ℝ) (hH : ‖H‖≤1) {level T : ℝ} (tp : 0<T) (slab : Icc 0 T⊆I)
    (early : ∀u,H (X.position t₀ u)≤level)
    (reference : ∀u∈Icc 0 C.period,level+108/10000≤H (C.position 0 u))
    (cap : ∀t∈Icc 0 T,∀u∈Icc 0 C.period,|curvature (C.position t) u|≤71/100)
    (length : (∫t in (0:ℝ)..T,Real.sqrt (∫u in (0:ℝ)..C.period,(U t u)^2*speed (C.position t) u))
        ≤455/100000) (terminal : Set.range (X.position t₁) ⊆ Set.range (C.position T)) :
    ∃ line : ℝ,(∀u,H (X.position t₀ u)<line) ∧ ∀u,line<H (X.position t₁ u) := by
  obtain ⟨line,a,b⟩:=C.normalPath_terminal_line (X.position t₀) path cu H hH tp slab early reference cap length
  refine ⟨line,a,?_⟩
  intro u
  obtain ⟨v,hv⟩:=terminal (Set.mem_range_self u)
  rw [←hv]
  exact b v

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.normalPath_terminal_line
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.normalPath_separates_timeSlices
