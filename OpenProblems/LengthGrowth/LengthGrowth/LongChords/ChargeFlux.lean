import LengthGrowth.LongChords.MaterialScore

/-! # Transport to arclength and elimination of spatial derivatives of the force -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {q d : ℝ} {Y : ClosedFrenetCurve} {P : PeriodicRegularPosition} {l : ℂ →L[ℝ] ℝ}
  {X : ForwardImmersion} {γ : ℝ → ℂ}

def pulled (P : PeriodicRegularPosition) (u : ℝ → ℝ) (s : ℝ) := u (P.arclengthInverse s)

theorem pulled_per (P : PeriodicRegularPosition) (p : Function.Periodic u P.period) :
    Function.Periodic (pulled P u) P.length :=
  fun x => by rw [pulled,pulled,P.inverse_add_length,p _]

theorem unit_projection (Y : ClosedFrenetCurve) (i : unitTest l) :
    LipschitzWith 1 (projection l Y.curve) := by
  have d (s) : HasDerivAt (projection l Y.curve) (l (Y.tangent s)) s :=
    l.hasFDerivAt.comp_hasDerivAt s (Y.curve_deriv s)
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (d x).differentiableAt)
  intro x
  rw [(d x).deriv]
  apply NNReal.coe_le_coe.mp
  rw [coe_nnnorm,Real.norm_eq_abs,NNReal.coe_one]
  exact (i _).trans_eq (Y.tangent_unit x)

theorem Winner.cg (i : Winner P l q L u) : Continuous (gap P.position l u) := by
  obtain ⟨k,d⟩ := Fit.lip i
  exact d.continuous.sub (l.continuous.comp P.smooth.continuous)

theorem Winner.pg (i : Winner P l q L u) :
    Function.Periodic (gap P.position l u) P.period :=
  fun s => by simp only [gap,Fit.per i s,P.periodic s]

theorem Winner.free (i : Winner P l q L u) (o : 0<L) :
    Free (gap P.position l u) (projection l P.position) :=
  Fit.free i (setup P l q o)

theorem Winner.lip_gap (i : Winner P l q L u) (o : 0<L) :
    ∃ k : ℝ≥0,LipschitzWith k (gap P.position l u) := by
  obtain ⟨k,h⟩ := projection_lip P l
  exact ⟨k,(i.free o).lip i.cg h⟩

theorem Winner.intrinsic (i : Winner P l q L u) (o : 0<L) (m : unitTest l) :
    LipschitzWith 1 (pulled P (gap P.position l u)) := by
  apply Free.lip _ (i.cg.comp P.inverse_continuous) (unit_projection P.closedFrenetCurve m)
  intro s e
  exact (P.inverse_continuous.tendsto s).eventually ((i.free o) _ e)

theorem Winner.derivative_bound (i : Winner P l q L u) (o : 0<L) (m : unitTest l)
    (d : DifferentiableAt ℝ (gap P.position l u) s) :
    |deriv (gap P.position l u) s|≤speed P.position s := by
  let v := gap P.position l u
  have k : HasDerivAt v (deriv v s) (P.arclengthInverse (P.arclength s)) := by
    rw [P.arclength_inverse_right];exact d.hasDerivAt
  have h : HasDerivAt (pulled P v)
      (deriv v s*(speed P.position s)⁻¹) (P.arclength s) := by
    unfold pulled
    simpa only [P.arclength_inverse_right,Function.comp_def] using
      k.comp (P.arclength s) (P.inverse_hasDerivAt _)
  have g := norm_deriv_le_of_lipschitz (x₀:=P.arclength s) (i.intrinsic o m)
  change ‖deriv (pulled P v) (P.arclength s)‖≤(1:ℝ) at g
  rw [h.deriv,Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos (speed_pos P.regular s),
    ←div_eq_mul_inv,div_le_iff₀ (speed_pos P.regular s),one_mul] at g
  exact g

end Variation

end

/-! ## Weighted charges and penalties in both coordinates -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {q d : ℝ} {Y : ClosedFrenetCurve} {P : PeriodicRegularPosition} {l : ℂ →L[ℝ] ℝ}
  {X : ForwardImmersion} {γ : ℝ → ℂ}

theorem inverse_interval (P : PeriodicRegularPosition) (cf : Continuous f) (x y : ℝ) :
    (∫ s in x..y,pulled P f s)=
      ∫ u in P.arclengthInverse x..P.arclengthInverse y,f u*speed P.position u := by
  have e := intervalIntegral.integral_comp_mul_deriv (f:=P.arclength) (g:=pulled P f)
    (a:=P.arclengthInverse x) (b:=P.arclengthInverse y)
    (fun u _ => P.arclength_hasDerivAt u)
    (speed_smooth P.smooth P.regular).continuous.continuousOn (cf.comp P.inverse_continuous)
  simpa only [Function.comp_apply,pulled,P.arclength_inverse_left,P.arclength_inverse_right] using e.symm

theorem Winner.control (i : Winner P l q L u) (o : 0<L) (m : unitTest l) :
    Control P.closedFrenetCurve q L (pulled P (gap P.position l u)) := by
  refine ⟨i.intrinsic o m,pulled_per P i.pg,?_⟩
  intro x y
  let f s := (curvature P.position s^2/2+L)*gap P.position l u s
  have cf : Continuous f :=
    ((((curvature_smooth P.smooth P.regular).continuous.pow 2).div_const 2).add
      continuous_const).mul i.cg
  have j : (∫ s in x..y, density P.closedFrenetCurve L s*pulled P (gap P.position l u) s)=
      ∫ t in P.arclengthInverse x..P.arclengthInverse y,
        charge (weight L P.position) (projection l P.position) u t := by
    simp_rw [density,P.closedFrenetCurve_curvature]
    rw [show (∫ s in x..y, (curvature P.position (P.arclengthInverse s)^2/2+L)*
      pulled P (gap P.position l u) s)=_ from inverse_interval P cf x y]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [charge,weight,f,gap,projection]
    ring
  rw [j]
  exact Fit.arc i (setup P l q o) _ _

theorem Winner.penalty_eq (i : Winner P l q L u) :
    (∫ s in 0..P.length, density P.closedFrenetCurve L s*pulled P (gap P.position l u) s^2)=
      penalty P.period (weight L P.position) (projection l P.position) u := by
  let f s := (curvature P.position s^2/2+L)*gap P.position l u s^2
  have cf : Continuous f :=
    ((((curvature_smooth P.smooth P.regular).continuous.pow 2).div_const 2).add
      continuous_const).mul (i.cg.pow 2)
  simp_rw [density,P.closedFrenetCurve_curvature]
  change (∫ s in 0..P.length,f (P.arclengthInverse s))=_
  rw [P.integral_comp_inverse cf,penalty]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [weight,f,gap,projection]
  ring

end Variation

end

/-! ## The periodic absolutely continuous flux -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {q d : ℝ} {Y : ClosedFrenetCurve} {P : PeriodicRegularPosition} {l : ℂ →L[ℝ] ℝ}
  {X : ForwardImmersion} {γ : ℝ → ℂ}

def flux (γ : ℝ → ℂ) (l : ℂ →L[ℝ] ℝ) (z : ℝ → ℝ) (s : ℝ) :=
  -(z s^2*curvature γ s)*slopeF γ s+
    (-2*z s*l (tangent γ s)*curvature γ s+z s^2*curvatureGradient γ s)*force γ s

theorem flux_per (P : PeriodicRegularPosition) (l : ℂ →L[ℝ] ℝ) (e : Function.Periodic u P.period) :
    Function.Periodic (flux P.position l u) P.period := by
  have fp := force_periodic P.smooth P.regular P.periodic
  have p : Function.Periodic (slopeF P.position) P.period :=
    arcDerivative_periodic P.smooth P.periodic
      ((force_smooth P.smooth P.regular).differentiable (by simp)) fp
  intro s
  simp only [flux,e s,p s,fp s,curvature_periodic P.smooth P.regular P.periodic s,
    curvatureGradient_periodic P.smooth P.regular P.periodic s,tangent_periodic P.smooth P.periodic s]

theorem flux_ac (P : PeriodicRegularPosition) (l : ℂ →L[ℝ] ℝ) (d : LipschitzWith k u) :
    AbsolutelyContinuousOnInterval (flux P.position l u) 0 P.period := by
  have ac {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : AbsolutelyContinuousOnInterval f 0 P.period :=
    (h.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
  have u₁ : AbsolutelyContinuousOnInterval u 0 P.period :=
    d.lipschitzOnWith.absolutelyContinuousOnInterval
  have u₂ : AbsolutelyContinuousOnInterval (fun s => u s^2) 0 P.period := by
    simp only [sq]; exact u₁.mul u₁
  have a := ac (curvature_smooth P.smooth P.regular)
  have b := ac (curvatureGradient_smooth P.smooth P.regular)
  have e := ac (force_smooth P.smooth P.regular)
  have c : AbsolutelyContinuousOnInterval (fun s => l (tangent P.position s)) 0 P.period :=
    ac (l.contDiff.comp (tangent_smooth P.smooth P.regular))
  exact ((u₂.mul a).neg.mul (ac (slopeF_smooth P))).add
    (((((u₁.const_mul (-2)).mul c).mul a).add (u₂.mul b)).mul e)

theorem Winner.square (i : Winner P l q L u) (o : 0<L) (s : ℝ) :
    HasDerivAt (fun y => gap P.position l u y^2)
      (-2*gap P.position l u s*(speed P.position s*l (tangent P.position s))) s := by
  obtain ⟨k,d⟩ := projection_lip P l
  exact (i.free o).square i.cg d (projection_deriv P l s)

theorem gradient_at (P : PeriodicRegularPosition) (s : ℝ) :
    P.closedFrenetCurve.curvature₁ s=curvatureGradient P.position (P.arclengthInverse s) := by
  have h : P.closedFrenetCurve.curvature=
      fun t => curvature P.position (P.arclengthInverse t) := funext P.closedFrenetCurve_curvature
  rw [←(P.closedFrenetCurve.curvature_deriv s).deriv,h]
  exact deriv_comp_arclength_inverse P.inverse_hasDerivAt
    ((curvature_smooth P.smooth P.regular).differentiable (by simp)) _

end Variation

end

/-! ## Material balance with the derivative of the discrepancy retained -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {q d : ℝ} {Y : ClosedFrenetCurve} {P : PeriodicRegularPosition} {l : ℂ →L[ℝ] ℝ}
  {X : ForwardImmersion} {γ : ℝ → ℂ}

def forcing (L z k j F : ℝ) :=
  -(z^2*F^2)+L*k*z^2*F+(3*k^2+2*L)* |z| * |F| +4* |z| * |j| * |F| +2* |k| * |F|

theorem forcing_upper {g V Q N : ℝ} (n : 0≤L) (v : |V|≤g)
    (b : |Q|≤1) (c : |N|≤1) (z k j F : ℝ) :
    (-(z^2*F^2)+L*k*z^2*F+(3*k^2+2*L)*z*N*F+4*z*Q*j*F)*g+
      2*V*Q*k*F≤forcing L z k j F*g := by
  have p := (abs_nonneg _).trans v
  have a₁ : z*N*F≤|z| * |F| := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) c) (abs_nonneg _)
  have a₂ : z*Q*j*F≤|z| * |j| * |F| := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_mul]
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg _) b
  have a₃ : V*Q*k*F≤g* |k| * |F| := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_mul]
    gcongr
    exact (mul_le_of_le_one_right (abs_nonneg _) b).trans v
  unfold forcing
  linarith only [mul_le_mul_of_nonneg_left a₁ (show 0≤(3*k^2+2*L)*g by positivity),
    mul_le_mul_of_nonneg_left a₂ p,a₃]

theorem Winner.balance (i : Winner P l q L u) (o : 0<L) (m : unitTest l)
    (d : DifferentiableAt ℝ (gap P.position l u) s) :
    raw P.position l L (gap P.position l u) s≤
      forcing L (gap P.position l u s) (curvature P.position s)
        (curvatureGradient P.position s) (force P.position s)*speed P.position s+
        deriv (flux P.position l (gap P.position l u)) s := by
  let x := P.position
  let z := gap x l u
  let Q (y) := l (tangent x y)
  let N (y) := l (normal x y)
  have hQ : |Q s|≤1 := (m _).trans_eq (tangent_unit P.regular _)
  have hN : |N s|≤1 := (m _).trans_eq (normal_unit P.regular _)
  have v := forcing_upper o.le (i.derivative_bound o m d) hQ hN (z s) (curvature x s)
    (curvatureGradient x s) (force x s)
  have hk := curvature_hasDerivAt P.smooth P.regular s
  have hj := curvatureGradient_hasDerivAt P.smooth P.regular s
  have hp := (slopeF_smooth P).differentiable (by simp) s
  have hF : HasDerivAt (force x) (speed x s*slopeF x s) s :=
    hasDerivAt_speed_smul_arcDerivative P.regular
      ((force_smooth P.smooth P.regular).differentiable (by simp)) s
  have hq : HasDerivAt Q (speed x s*curvature x s*N s) s := by
    unfold Q N x
    simpa only [Function.comp_def,←Complex.real_smul,map_smul,smul_eq_mul] using
      l.hasFDerivAt.comp_hasDerivAt s (tangent_hasDerivAt P.smooth P.regular s)
  have h := i.square o s
  have der := (((h.mul hk).neg.mul hp.hasDerivAt).add
    (((((d.hasDerivAt.const_mul (-2)).mul hq).mul hk).add (h.mul hj)).mul hF))
  rw [show deriv (flux P.position l (gap P.position l u)) s=_ from der.deriv]
  apply (sub_le_iff_le_add).mp
  apply le_trans _ v
  apply le_of_eq
  simp only [raw,massRate,weight,force,Q,N,z,x,Pi.add_apply,Pi.mul_apply,Pi.neg_apply]
  ring

end Variation

end

/-! ## Passage from material time differentiation to an arclength integral -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {q d : ℝ} {Y : ClosedFrenetCurve} {P : PeriodicRegularPosition} {l : ℂ →L[ℝ] ℝ}
  {X : ForwardImmersion} {γ : ℝ → ℂ}

def intrinsicRate (Y : ClosedFrenetCurve) (L : ℝ) (z : ℝ → ℝ) (s : ℝ) :=
  forcing L (z s) (Y.curvature s) (Y.curvature₁ s) (Y.force s)

theorem rate_cont (Y : ClosedFrenetCurve) (L : ℝ) (d : Continuous u) :
    Continuous (intrinsicRate Y L u) := by
  have := Y.curvature_continuous
  have := Y.curvature₁_continuous
  have := Y.force_continuous
  unfold intrinsicRate forcing
  fun_prop

theorem Winner.spatial (i : Winner P l q L u) (o : 0<L) (m : unitTest l) :
    (∫ s in 0..P.period,raw P.position l L (gap P.position l u) s)≤
      ∫ s in 0..P.length,intrinsicRate P.closedFrenetCurve L (pulled P (gap P.position l u)) s := by
  let z := gap P.position l u
  let b := flux P.position l z
  let f s := forcing L (z s) (curvature P.position s)
    (curvatureGradient P.position s) (force P.position s)
  have c : Continuous f := by
    have hz : Continuous z := i.cg
    have := (curvature_smooth P.smooth P.regular).continuous
    have := (curvatureGradient_smooth P.smooth P.regular).continuous
    have := (force_smooth P.smooth P.regular).continuous
    unfold f forcing
    fun_prop
  obtain ⟨k,d⟩ := i.lip_gap o
  have ac : AbsolutelyContinuousOnInterval b 0 P.period := flux_ac P l d
  have ep : b P.period=b 0 := by
    simpa only [zero_add] using flux_per P l i.pg 0
  have zero : (∫ s in 0..P.period,deriv b s)=0 := by
    rw [ac.integral_deriv_eq_sub,ep,sub_self]
  have k₁ : IntervalIntegrable (fun s => f s*speed P.position s) volume 0 P.period :=
    (c.mul (speed_smooth P.smooth P.regular).continuous).intervalIntegrable _ _
  have j : (∫ s in 0..P.period,raw P.position l L z s)≤
      ∫ s in 0..P.period,f s*speed P.position s+deriv b s := by
    apply intervalIntegral.integral_mono_ae P.period_pos.le
      ((raw_cont P l L i.cg).intervalIntegrable _ _) (k₁.add ac.intervalIntegrable_deriv)
    filter_upwards [d.ae_differentiableAt_real] with s ds
    exact i.balance o m ds
  rw [intervalIntegral.integral_add k₁ ac.intervalIntegrable_deriv,zero,add_zero,
    ←P.integral_comp_inverse c] at j
  apply j.trans_eq
  apply intervalIntegral.integral_congr
  intro s _
  simp only [f,intrinsicRate,P.closedFrenetCurve_curvature,gradient_at,
    P.closedFrenetCurve_force,pulled,z]

end Variation

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Variation.Winner.derivative_bound
#print axioms LengthGrowth.LongChords.Variation.Winner.control
#print axioms LengthGrowth.LongChords.Variation.Winner.penalty_eq
#print axioms LengthGrowth.LongChords.Variation.Winner.square
#print axioms LengthGrowth.LongChords.Variation.flux_ac
#print axioms LengthGrowth.LongChords.Variation.Winner.balance
#print axioms LengthGrowth.LongChords.Variation.Winner.spatial
