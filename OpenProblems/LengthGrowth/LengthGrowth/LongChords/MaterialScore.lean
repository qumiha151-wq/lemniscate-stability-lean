import LengthGrowth.LongChords.ScalarSupports

/-! # Continuity at the initial time and differentiation of a fixed material competitor -/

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

def projection (l : ℂ →L[ℝ] ℝ) (γ : ℝ → ℂ) (s : ℝ) := l (γ s)
def weight (L : ℝ) (γ : ℝ → ℂ) (s : ℝ) :=
  (curvature γ s^2/2+L)*speed γ s
def unitTest (l : ℂ →L[ℝ] ℝ) := ∀ z, |l z|≤‖z‖

def profile (P : PeriodicRegularPosition) (l : ℂ →L[ℝ] ℝ) (q L : ℝ) :=
  selected P.period (q^2) (weight L P.position) (projection l P.position)

def score (P : PeriodicRegularPosition) (l : ℂ →L[ℝ] ℝ) (q L : ℝ) :=
  value P.period (q^2) (weight L P.position) (projection l P.position)

def Winner (P : PeriodicRegularPosition) (l : ℂ →L[ℝ] ℝ) (q L : ℝ) (u : ℝ → ℝ) :=
  Fit P.period (q^2) (weight L P.position) (projection l P.position) u

theorem smooth_lip (e : 0<p) (c : ContDiff ℝ ∞ f) (h : Function.Periodic f p) :
    ∃ k : ℝ≥0,LipschitzWith k f :=
  periodic_lip_of_deriv e (fun s => (c.differentiable (by simp) s).hasDerivAt)
    (c.continuous_deriv (by simp)) (shifted h)

theorem weight_smooth (P : PeriodicRegularPosition) (L : ℝ) :
    ContDiff ℝ ∞ (weight L P.position) :=
  ((((curvature_smooth P.smooth P.regular).pow 2).div_const 2).add contDiff_const).mul
    (speed_smooth P.smooth P.regular)

theorem weight_pos (P : PeriodicRegularPosition) (o : 0<L) (x : ℝ) :
    0<weight L P.position x :=
  mul_pos (by positivity) (speed_pos P.regular _)

theorem setup (P : PeriodicRegularPosition) (l : ℂ →L[ℝ] ℝ) (q : ℝ) (o : 0<L) :
    Problem P.period (q^2) (weight L P.position) (projection l P.position) := by
  refine ⟨P.period_pos,sq_nonneg _,(weight_smooth P L).continuous,?_,
    l.continuous.comp P.smooth.continuous,?_,weight_pos P o⟩
  · intro s
    simp only [weight,curvature_periodic P.smooth P.regular P.periodic s,
      speed_periodic P.smooth P.periodic s]
  intro s
  simp only [projection,P.periodic s]

theorem projection_lip (P : PeriodicRegularPosition) (l : ℂ →L[ℝ] ℝ) :
    ∃ k : ℝ≥0,LipschitzWith k (projection l P.position) :=
  smooth_lip P.period_pos (l.contDiff.comp P.smooth)
    (fun s => by simp only [projection,P.periodic s])

theorem winner (P : PeriodicRegularPosition) (l : ℂ →L[ℝ] ℝ) (q : ℝ) (o : 0<L) :
    Winner P l q L (profile P l q L) := by
  have e := setup P l q o
  obtain ⟨k,d⟩ := projection_lip P l
  obtain ⟨j,w⟩ := smooth_lip P.period_pos (weight_smooth P L) e.pw
  exact exists_fit e w d

theorem projection_deriv (P : PeriodicRegularPosition) (l : ℂ →L[ℝ] ℝ) (s : ℝ) :
    HasDerivAt (projection l P.position)
      (speed P.position s*l (tangent P.position s)) s := by
  unfold projection
  simpa only [Function.comp_def,map_smul,smul_eq_mul] using
    l.hasFDerivAt.comp_hasDerivAt s (position_hasDerivAt P.smooth P.regular s)

theorem score_top (P : PeriodicRegularPosition) (m : unitTest l) (q : ℝ) (o : 0<L) :
    score P l q L≤q^2*P.length := by
  obtain ⟨k,d⟩ := projection_lip P l
  have i := Fit.top (winner P l q o) (setup P l q o) d
  apply i.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply intervalIntegral.integral_mono_on P.period_pos.le (finite d _ _)
    ((speed_smooth P.smooth P.regular).continuous.intervalIntegrable _ _)
  intro s _
  rw [(projection_deriv P l s).deriv,abs_mul,abs_of_pos (speed_pos P.regular _)]
  exact mul_le_of_le_one_right (speed_pos P.regular _).le
    ((m _).trans_eq (tangent_unit P.regular _))

end Variation

end

/-! ## Continuous optimized value along the flow including the initial time -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {q d : ℝ} {Y : ClosedFrenetCurve} {P : PeriodicRegularPosition} {l : ℂ →L[ℝ] ℝ}
  {X : ForwardImmersion} {γ : ℝ → ℂ}

def along (X : ForwardImmersion) (l : ℂ →L[ℝ] ℝ) (q L t : ℝ) :=
  value X.period (q^2) (weight L (X.position t)) (projection l (X.position t))

def support (X : ForwardImmersion) (l : ℂ →L[ℝ] ℝ) (q L : ℝ) (u : ℝ → ℝ) (t : ℝ) :=
  cost X.period (q^2) (weight L (X.position t)) (projection l (X.position t)) u

theorem along_cont (X : ForwardImmersion) (l : ℂ →L[ℝ] ℝ) (q : ℝ) (o : 0<L) :
    ContinuousOn (along X l q L) (Ici 0) := by
  have cx : ContinuousOn (fun z : ℝ×ℝ => X.position z.1 z.2) (Ici 0 ×ˢ univ) := by
    simpa only [iteratedDeriv_zero] using X.spatial_jets_continuous 0 (by norm_num)
  apply value_continuous (W:=fun t => weight L (X.position t))
    (F:=fun t => projection l (X.position t))
  · exact (((X.curvature_continuousOn.pow 2).div_const 2).add continuousOn_const).mul
      X.speed_continuousOn
  · exact l.continuous.comp_continuousOn cx
  · exact fun _ e => setup (X.regularPositionAt e) l q o
  exact fun _ e => winner (X.regularPositionAt e) l q o

theorem along_le (X : ForwardImmersion) (l : ℂ →L[ℝ] ℝ) (q : ℝ) (o : 0<L)
    (d : LipschitzWith k u) (per : Function.Periodic u X.period) (n : 0≤t) :
    along X l q L t≤support X l q L u t :=
  Fit.best (winner (X.regularPositionAt n) l q o) u d per

theorem time_projection (hf : X.IsNormalFEF) (l : ℂ →L[ℝ] ℝ) (h : 0<t) (x : ℝ) :
    deriv (fun r => projection l (X.position r) x) t =
      -force (X.position t) x*l (normal (X.position t) x) := by
  have hd := l.hasFDerivAt.comp_hasDerivAt t (hf t h x)
  unfold projection
  simpa only [Function.comp_def,←Complex.ofReal_neg,←Complex.real_smul,
    map_smul,smul_eq_mul] using hd.deriv

def slopeF (γ : ℝ → ℂ) := arcDerivative γ (force γ)
def massRate (γ : ℝ → ℂ) (L s : ℝ) :=
  -curvature γ s*deriv (slopeF γ) s+
  (L-curvature γ s^2/2)*speed γ s*curvature γ s*force γ s

theorem time_weight (hf : X.IsNormalFEF) (L : ℝ) (h : 0<t) (x : ℝ) :
    deriv (fun r => weight L (X.position r) x) t=massRate (X.position t) L x := by
  let c := X.interior
  have ht : t ∈ Ioi 0 := h
  have k := joint_smooth_time_hasDerivAt c.time_open
    (f:=fun y => curvature (c.position y)) c.curvature_joint_smooth ht x
  have g := c.speed_time_hasDerivAt ht x
  have j : HasDerivAt (fun r => weight L (c.position r) x) _ t :=
    ((((k.pow 2).div_const 2).add_const L).mul g)
  have a := c.curvature_metric_rate_identity ht x
  have m := X.interior_isNormalFEF hf
  have ns : c.velocityGradientNormal t=fun s => -slopeF (c.position t) s :=
    funext (fun s => (c.arcTurn_frameRate m ht s).1)
  have dp := (arcDerivative_smooth (c.position_slice_smooth ht) (c.immersion _ ht)
    (force_smooth (c.position_slice_smooth ht) (c.immersion _ ht))).differentiable (by simp) x
  have dv : deriv (c.velocityGradientNormal t) x= -deriv (slopeF (c.position t)) x := by
    rw [ns];exact dp.hasDerivAt.neg.deriv
  rw [dv,(c.arcTurn_frameRate m ht x).2] at a
  change deriv (fun r => weight L (c.position r) x) t=massRate (c.position t) L x
  rw [j.deriv,massRate,(c.arcTurn_frameRate m ht x).2]
  norm_num
  linear_combination (curvature (c.position t) x)*a

end Variation

end

/-! ## First material variation without differentiating the minimizing profile -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {q d : ℝ} {Y : ClosedFrenetCurve} {P : PeriodicRegularPosition} {l : ℂ →L[ℝ] ℝ}
  {X : ForwardImmersion} {γ : ℝ → ℂ}

def raw (γ : ℝ → ℂ) (l : ℂ →L[ℝ] ℝ) (L : ℝ) (z : ℝ → ℝ) (s : ℝ) :=
  massRate γ L s * z s^2+weight L γ s*(2*z s*(force γ s*l (normal γ s)))

def gap (γ : ℝ → ℂ) (l : ℂ →L[ℝ] ℝ) (u : ℝ → ℝ) (s : ℝ) :=
  u s - l (γ s)

theorem slopeF_smooth (P : PeriodicRegularPosition) :
    ContDiff ℝ ∞ (slopeF P.position) :=
  arcDerivative_smooth P.smooth P.regular (force_smooth P.smooth P.regular)

theorem raw_cont (P : PeriodicRegularPosition) (l : ℂ →L[ℝ] ℝ) (L : ℝ) (d : Continuous u) :
    Continuous (raw P.position l L u) := by
  have := (slopeF_smooth P).continuous_deriv (by simp)
  have := (weight_smooth P L).continuous
  have := (force_smooth P.smooth P.regular).continuous
  have := (curvature_smooth P.smooth P.regular).continuous
  have := (normal_smooth P.smooth P.regular).continuous
  have := (speed_smooth P.smooth P.regular).continuous
  unfold raw massRate
  fun_prop

theorem support_derivative (hf : X.IsNormalFEF) (l : ℂ →L[ℝ] ℝ) (q L : ℝ)
    (h : 0<t) (cu : Continuous u) : HasDerivAt (support X l q L u)
      (∫ x in 0..X.period,raw (X.position t) l L (gap (X.position t) l u) x) t := by
  have w : ContDiffOn ℝ ∞ (fun z : ℝ×ℝ => weight L (X.position z.1) z.2) (Ioi 0 ×ˢ univ) :=
    ((((X.interior.curvature_joint_smooth).pow 2).div_const 2).add contDiffOn_const).mul
      X.interior.speed_joint_smooth
  have f : ContDiffOn ℝ ∞ (fun z : ℝ×ℝ => projection l (X.position z.1) z.2) (Ioi 0 ×ˢ univ) :=
    l.contDiff.comp_contDiffOn X.interior_joint_smooth
  apply (cost_derivative (W:=fun y => weight L (X.position y))
    (F:=fun y => projection l (X.position y)) isOpen_Ioi w f cu (show t ∈ Ioi 0 from h)
    (q^2) X.period).congr_deriv
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [time_weight hf L h x,time_projection hf l h x,neg_mul,neg_neg]
  rfl

end Variation

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Variation.winner
#print axioms LengthGrowth.LongChords.Variation.score_top
#print axioms LengthGrowth.LongChords.Variation.along_cont
#print axioms LengthGrowth.LongChords.Variation.time_weight
#print axioms LengthGrowth.LongChords.Variation.support_derivative
