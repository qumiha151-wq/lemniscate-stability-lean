import PhaseHullFlow.BranchBounds

/-! # Two weighted variation identities on the original physical slab -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

namespace Detector

def Joint (Y : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => Y z.1 z.2) (Ioi 0 ×ˢ (univ : Set ℝ))

def curvatureAt (p : Flow T K M) (t : ℝ) := (dataAt p t).u
def pulse (p : Flow T K M) (t x : ℝ) :=
  scale K*deriv (fun r => curvatureAt p r x) t
def forceD (S : Sample P ε) (x : ℝ) := ε*(deriv S.f x/S.ρ x)

theorem joint_u (p : Flow T K M) : Joint (curvatureAt p) := by
  apply (p.shape.interior.curvature_joint_smooth.div_const K).congr
  intro z i
  simp only [curvatureAt,dataAt,Geometry.sample,curveAt,regularPositionAt,
    max_eq_right ((mem_Ioi.mp i.1).le),ForwardImmersion.interior]

theorem joint_p (p : Flow T K M) : Joint (fun t => (dataAt p t).p) := by
  apply (p.shape.interior.curvatureGradient_joint_smooth.div_const (K^2)).congr
  intro z i
  simp only [dataAt,Geometry.sample,curveAt,regularPositionAt,
    max_eq_right ((mem_Ioi.mp i.1).le),ForwardImmersion.interior]

theorem joint_rho (p : Flow T K M) : Joint (fun t => (dataAt p t).ρ) := by
  apply (p.shape.interior.speed_joint_smooth.div_const K).congr
  intro z i
  simp only [dataAt,Geometry.sample,curveAt,regularPositionAt,
    max_eq_right ((mem_Ioi.mp i.1).le),ForwardImmersion.interior]

theorem joint_point (p : Flow T K M) (J : Projection) : Joint (Geometry.point p J) := by
  apply (((J.L.contDiff.comp_contDiffOn p.shape.interior.joint_smooth).sub
    (contDiffOn_const (c:=J.L (p.shape.position 0 0)))).div_const K).congr
  intro z i
  simp only [Geometry.point,lane,Geometry.component,curveAt,regularPositionAt,
    max_eq_right ((mem_Ioi.mp i.1).le),ForwardImmersion.interior,Function.comp_apply]

theorem smooth_pulse (p : Flow T K M) (i : 0<t) : ContDiff ℝ ∞ (pulse p t) := by
  have y := joint_smooth_deriv_time (f:=curvatureAt p) isOpen_Ioi (joint_u p)
  exact contDiff_const.mul (joint_smooth_space_slice
    (f:=fun t x => deriv (fun s => curvatureAt p s x) t) y (mem_Ioi.mpr i))
end Detector

end

/-! ## Commuting the time derivative with the curvature differential -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

namespace Detector

theorem pulse_time (p : Flow T K M) (i : 0<t) (x) :
    HasDerivAt (fun s => (dataAt p s).u x) (pulse p t x/scale K) t := by
  have h := (dataAt p t).high
  rw [pulse,mul_div_cancel_left₀ _ h.ne']
  exact joint_smooth_time_hasDerivAt (f:=curvatureAt p) isOpen_Ioi (joint_u p) (mem_Ioi.mpr i) _

theorem pulse_deriv (p : Flow T K M) (i : 0<t) (x) :
    HasDerivAt (fun s => (dataAt p s).ρ x*(dataAt p s).p x)
      (deriv (pulse p t) x) t := by
  have h := joint_smooth_deriv_space (f:=curvatureAt p) isOpen_Ioi (joint_u p)
  have m := joint_smooth_time_hasDerivAt (f:=fun s => deriv (curvatureAt p s))
    isOpen_Ioi h (mem_Ioi.mpr i) x
  rw [actual_time_space_deriv_commute isOpen_Ioi (joint_u p) (mem_Ioi.mpr i) x] at m
  have c := joint_smooth_deriv_time (f:=curvatureAt p) isOpen_Ioi (joint_u p)
  have a := (joint_smooth_space_slice (f:=fun t x => deriv (fun s => curvatureAt p s x) t)
    c (mem_Ioi.mpr i)).differentiable (by simp)
  unfold pulse
  rw [((a x).hasDerivAt.const_mul (scale K)).deriv]
  apply (m.const_mul (scale K)).congr_of_eventuallyEq
  filter_upwards with s
  have b := (dataAt p s).high
  rw [curvatureAt,((dataAt p s).du x).deriv]
  field_simp

theorem pulse_seam (p : Flow T K M) (t) : pulse p t p.shape.period=pulse p t 0 := by
  have q : (fun s => curvatureAt p s p.shape.period)=(fun s => curvatureAt p s 0) :=
    funext fun s => seam (dataAt p s).pu
  unfold pulse
  rw [q]

theorem pulse_value (p : Flow T K M) (i : 0<t) (x) :
    pulse p t x = scale K*((-deriv (arcDerivative (p.shape.position t)
      (force (p.shape.position t))) x / speed (p.shape.position t) x -
      curvature (p.shape.position t) x*(curvature (p.shape.position t) x*
        force (p.shape.position t) x))/K) := by
  let m := p.shape.interior
  have a : t∈Ioi (0:ℝ) := i
  have hf : m.IsNormalFEF := p.flow
  have h := (m.curvature_time_hasDerivAt a x).div_const K
  have z := h.congr_of_eventuallyEq (f₁:=fun r => curvatureAt p r x) (by
    filter_upwards [Ioi_mem_nhds i] with r l
    simp only [curvatureAt,dataAt,Geometry.sample,curveAt,regularPositionAt,m,
      ForwardImmersion.interior,max_eq_right (show 0<r from l).le])
  have w : m.velocityGradientNormal t=fun y => -arcDerivative (m.position t) (force (m.position t)) y :=
    funext fun y => (m.arcTurn_frameRate hf a y).1
  rw [pulse,z.deriv,w,deriv.fun_neg,(m.arcTurn_frameRate hf a x).2]
  rfl
end Detector

end

/-! ## Checking the scaled curvature equation for the free flow -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

namespace Detector

theorem forceD_value (p : Flow T K M) (i : 0<t) :
    forceD (dataAt p t) =
      fun x => arcDerivative (p.shape.position t) (force (p.shape.position t)) x/K^2 := by
  ext x
  have a := p.zoom
  have s := speed_pos (p.shape.regularPositionAt i.le).regular x
  simp only [forceD,dataAt,Geometry.sample,curveAt,regularPositionAt,max_eq_right i.le,
    deriv_div_const,scale,arcDerivative,smul_eq_mul] at s ⊢
  field_simp

theorem rates (p : Flow T K M) (i : 0<t) :
    Rates (dataAt p t) (pulse p t) (forceD (dataAt p t)) := by
  let S := dataAt p t
  refine ⟨(smooth_pulse p i).differentiable (by simp),pulse_seam _ _,?_,?_,?_,?_⟩
  · unfold forceD
    rw [seam S.pdf,seam S.pr]
  · intro x
    apply (S.df x).hasDerivAt.congr_deriv
    change deriv S.f x=S.ρ x/scale K*forceD S x
    unfold forceD
    have a := S.high
    have b := S.speed x
    field_simp
  · intro x
    let r := p.shape.regularPositionAt i.le
    have a := p.zoom
    have s := speed_pos r.regular x
    have d := (arcDerivative_smooth r.smooth r.regular (force_smooth r.smooth r.regular)).differentiable
      (by simp)
    rw [forceD_value p i,pulse_value p i]
    apply ((d x).hasDerivAt.div_const (K^2)).congr_deriv
    simp only [dataAt,Geometry.sample,curveAt,regularPositionAt,r,max_eq_right i.le,scale] at s ⊢
    field_simp
    ring
  intro x
  unfold Sample.F forceD
  ring

theorem mass_rate (p : Flow T K M) (i : 0<t) (x) :
    HasDerivAt (fun s => (dataAt p s).ρ x*(dataAt p s).mu x)
      (deriv (dataAt p t).F x-(dataAt p t).ρ x*((dataAt p t).f x^2-
        scale K*(dataAt p t).u x*(dataAt p t).f x)) t := by
  have u : Joint (fun t x => (dataAt p t).ρ x*(dataAt p t).mu x) :=
    (show Joint _ from joint_rho p).mul ((((joint_u p).pow 2).div_const _).add contDiffOn_const)
  apply (joint_smooth_time_hasDerivAt (f:=fun s x => (dataAt p s).ρ x*(dataAt p s).mu x)
    isOpen_Ioi u (mem_Ioi.mpr i) x).congr_deriv
  have a : (fun s => (dataAt p s).ρ x*(dataAt p s).mu x) =ᶠ[𝓝 t]
      (fun s => densityB (p.shape.position s) K x) := by
    filter_upwards [Ioi_mem_nhds i] with r l
    change densityB (p.shape.position (max 0 r)) K x=_
    rw [max_eq_right (show 0<r from l).le]
  rw [a.deriv_eq,Geometry.balance_point p i x,dataAt,current_eq]
  simp only [curveAt,regularPositionAt,max_eq_right i.le,Geometry.sample,densityH]
end Detector

end

/-! ## Differentiation modulo a periodic spatial flux -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

namespace Detector

theorem integral_rate (j : Joint X) (i : 0<t)
    (h : ∀ x,HasDerivAt (fun r => X r x) (g x) t)
    (k : Continuous q) (z : l P=l 0)
    (w : ∀ x,HasDerivAt l (g x-S.ρ x*q x) x) :
    HasDerivAt (fun t => ∫ x in 0..P,X t x) (line S q) t := by
  have d := hasDerivAt_intervalIntegral_of_jointC1 (F:=X) (a:=0) (b:=P) isOpen_Ioi
    (j.of_le (by simp)) (mem_Ioi.mpr i)
  have a := joint_smooth_deriv_time (f:=X) isOpen_Ioi j
  have c := (joint_smooth_space_slice (f:=fun t x => deriv (fun r => X r x) t) a
    (mem_Ioi.mpr i)).continuous
  have H : (fun x => deriv (fun r => X r x) t)=g := funext fun x => (h x).deriv
  rw [H] at c d
  have u : Continuous (fun x => S.ρ x*q x) := S.cr.mul k
  have v := flux_zero z w (c.sub u)
  rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) (line_int S k)] at v
  exact d.congr_deriv (sub_eq_zero.mp v)

def localJ (c : ℝ) (p : Flow T K M) (J : Projection) (F : ℝ → ℝ) (t x : ℝ) :=
  F (Geometry.point p J t x)*mark c ((dataAt p t).u x) ((dataAt p t).p x)*
    ((dataAt p t).ρ x*(dataAt p t).p x)

def valueJ (c : ℝ) (p : Flow T K M) (J : Projection) (F : ℝ → ℝ) (t : ℝ) :=
  markTest c (dataAt p t) F (lane p J t)

def valueE (p : Flow T K M) (J : Projection) (F : ℝ → ℝ) (t : ℝ) :=
  areaTest (dataAt p t) F (lane p J t)

def localE (p : Flow T K M) (J : Projection) (F : ℝ → ℝ) (t x : ℝ) :=
  F (Geometry.point p J t x)*((dataAt p t).ρ x*(dataAt p t).mu x)

theorem integralJ (c : ℝ) (p : Flow T K M) (J : Projection) (F : ℝ → ℝ) :
    valueJ c p J F=(fun t => ∫ x in 0..p.shape.period,localJ c p J F t x) := by
  funext t
  apply intervalIntegral.integral_congr
  intro x _
  unfold localJ Geometry.point
  ring

theorem integralE (p : Flow T K M) (J : Projection) (F : ℝ → ℝ) :
    valueE p J F=(fun t => ∫ x in 0..p.shape.period,localE p J F t x) := by
  funext t
  apply intervalIntegral.integral_congr
  intro x _
  unfold localE Geometry.point
  ring
end Detector

end

/-! ## The two local identities in physical time -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

namespace Detector

theorem jointJ (p : Flow T K M) (J : Projection) (c : ℝ) (i : ContDiff ℝ ∞ F) :
    Joint (localJ c p J F) :=
  ((i.comp_contDiffOn (joint_point p J)).mul
    (((gate_smooth c).comp_contDiffOn (joint_u p)).mul
      ((side_smooth c).comp_contDiffOn (joint_p p)))).mul ((joint_rho p).mul (joint_p p))

theorem jointE (p : Flow T K M) (J : Projection) (i : ContDiff ℝ ∞ F) :
    Joint (localE p J F) :=
  (i.comp_contDiffOn (joint_point p J)).mul ((joint_rho p).mul
    ((((joint_u p).pow 2).div_const _).add contDiffOn_const))

theorem rateJ (i : ContDiff ℝ ∞ F) (j : 0<t) (h : (dataAt p t).Bounds c L)
    (J : Projection) : HasDerivAt (valueJ c p J F) (line (dataAt p t) (netJ c F (lane p J t))) t := by
  rw [integralJ]
  refine integral_rate (jointJ p J c i) j ?_ (netJ_ct _ i _)
    (fluxJ_seam (rates p j) _ _ _) (fluxJ_slope h (rates p j) _ i)
  intro x
  have d := (i.differentiable (by simp) _).hasDerivAt.comp t (Geometry.material p J j x)
  have z := (joint_smooth_time_hasDerivAt (f:=fun r => (dataAt p r).p) isOpen_Ioi
    (joint_p p) (mem_Ioi.mpr j) x).continuousAt
  have k := mark_chain (f:=fun s => (dataAt p s).u x) (g:=fun s => (dataAt p s).p x) h.positive (h.stress x) (pulse_time p j x) z
  apply ((d.fun_mul k).fun_mul (pulse_deriv p j x)).congr_deriv
  simp only [rawJ,Geometry.point,Function.comp_apply,normalRate]
  ring

theorem rateE (i : ContDiff ℝ ∞ F) (j : 0<t)
    (J : Projection) : HasDerivAt (valueE p J F) (line (dataAt p t) (netE F (lane p J t))) t := by
  rw [integralE]
  refine integral_rate (jointE p J i) j ?_ (netE_ct i _)
    (fluxE_seam _ _) (fluxE_slope (rates p j) _ i)
  intro x
  have d := (i.differentiable (by simp) _).hasDerivAt.comp t (Geometry.material p J j x)
  exact d.fun_mul (mass_rate p j x)
end Detector

end

/-! ## Continuity through time zero -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

namespace Detector

theorem continuous_tests (a : SmoothStart p) (J : Projection) (i : Continuous F) (c : ℝ) :
    Continuous (valueJ c p J F) ∧ Continuous (valueE p J F) := by
  have X : Continuous (Function.uncurry (Geometry.point p J)) :=
    a.continuous (fun γ x => (J.L (γ x)-J.L (p.shape.position 0 0))/K)
      fun d => (((J.L.continuous.comp_continuousOn d.joint_smooth.continuousOn).sub
        continuousOn_const).div_const K)
  have b := a.continuous (fun γ x => speed γ x/K)
    (fun d => d.speed_joint_smooth.continuousOn.div_const K)
  have u := a.continuous (fun γ x => curvature γ x/K)
    (fun d => d.curvature_joint_smooth.continuousOn.div_const K)
  have m := a.continuous (fun γ x => curvatureGradient γ x/K^2)
    (fun d => d.curvatureGradient_joint_smooth.continuousOn.div_const (K^2))
  have D : Continuous (Function.uncurry (localJ c p J F)) :=
    ((i.comp X).mul (((gate_smooth c).continuous.comp u).mul
      ((side_smooth c).continuous.comp m))).mul (b.mul m)
  have E : Continuous (Function.uncurry (localE p J F)) :=
    (i.comp X).mul (b.mul (((u.pow 2).div_const 2).add (continuous_const (y:=(scale K)^2))))
  rw [integralJ,integralE]
  exact ⟨intervalIntegral.continuous_parametric_intervalIntegral_of_continuous D continuous_const,
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous E continuous_const⟩
end Detector

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Detector.joint_u
#print axioms MigrationGeometry.PhaseHulls.Detector.joint_p
#print axioms MigrationGeometry.PhaseHulls.Detector.joint_point
#print axioms MigrationGeometry.PhaseHulls.Detector.smooth_pulse
#print axioms MigrationGeometry.PhaseHulls.Detector.pulse_deriv
#print axioms MigrationGeometry.PhaseHulls.Detector.pulse_value
#print axioms MigrationGeometry.PhaseHulls.Detector.rates
#print axioms MigrationGeometry.PhaseHulls.Detector.mass_rate
#print axioms MigrationGeometry.PhaseHulls.Detector.integral_rate
#print axioms MigrationGeometry.PhaseHulls.Detector.rateJ
#print axioms MigrationGeometry.PhaseHulls.Detector.rateE
#print axioms MigrationGeometry.PhaseHulls.Detector.continuous_tests
