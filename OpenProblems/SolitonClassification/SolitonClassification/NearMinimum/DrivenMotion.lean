import SolitonClassification.NearMinimum.CutWaveBridge

/-! # Exact physical rates in the inverse phase chart -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral PhaseOrder
namespace Cubic

variable {l : Launch} {σ t b k a : ℝ} {X : ℝ → ℝ} {v : Vector4}

/-- The dimensionless correction to the arclength velocity of the phase. -/
def factor (v : Vector4) := 1+Frame.shape v*v 2/(2*Frame.root v^3)

def velocity (v : Vector4) := Frame.root v*factor v/√2

/-- A local inverse for the phase of a positively stressed, driven curve.
The phase starts from the signed branch at the cut. -/
structure Chart (l : Launch) (σ t : ℝ) (X : ℝ → ℝ) : Prop where
  pos : 0<t
  real : 0<l.a
  unit : l.a^2+l.b^2=1
  mag : 0<Frame.mag (l.curve (X t))
  head : Frame.shape (l.curve (X t))=shape σ t
  tail : Frame.slope (l.curve (X t))=slope σ t
  fast : 0<factor (l.curve (X t))
  derivative : HasDerivAt X ((3*t^2/√2)/velocity (l.curve (X t))) t

def read (l : Launch) (σ t : ℝ) (X : ℝ → ℝ) :=
  (⟨shape σ t,slope σ t,t⁻¹,l.k*t,l.P,l.B,l.a,Frame.root (l.curve (X t))/t,
    -Frame.along (l.curve (X t)),Frame.across (l.curve (X t)),
    Frame.Jc l.drive (l.curve (X t))⟩ : State)

theorem point_eq (l : Launch) (σ b t : ℝ) (X : ℝ → ℝ) :
    (l.view σ b X).point l.k σ t=read l σ t X := by simp only [Launch.view,Arc.point,read]

namespace Chart
variable (e : Chart l σ t X)
include e

theorem root : 0<Frame.root (l.curve (X t)) := Frame.positive e.mag
theorem amp : 0<(read l σ t X).A := div_pos e.root e.pos

theorem k_eq : (read l σ t X).k=l.k := by
  change l.k*t*t⁻¹=l.k
  field_simp [e.pos.ne']
theorem b_eq : (read l σ t X).b=l.b := by rw [State.b,e.k_eq];rfl
theorem h_eq : (read l σ t X).h=Frame.shape (l.curve (X t)) := e.head.symm
theorem v_eq : (read l σ t X).v=Frame.slope (l.curve (X t)) := e.tail.symm

theorem p_eq : (read l σ t X).p=l.curve (X t) 2 := by
  rw [State.p,State.u,e.h_eq,e.v_eq,←Frame.normal e.mag]
  change -_* -Frame.along _+_=_
  rw [neg_mul_neg];rfl

theorem speed : 1+(read l σ t X).i^3*(read l σ t X).skew=factor (l.curve (X t)) := by
  rw [State.skew,State.m,e.h_eq,e.p_eq,factor]
  change 1+t⁻¹^3*(_/(2*(Frame.root (l.curve (X t))/t)^3))=_
  field_simp [e.pos.ne',e.root.ne']

theorem G : (read l σ t X).G=(factor (l.curve (X t)))⁻¹ := by rw [State.G,e.speed]

theorem inverse : HasDerivAt X (3*t^2*(read l σ t X).G/Frame.root (l.curve (X t))) t := by
  apply e.derivative.congr_deriv
  rw [velocity,e.G]
  field_simp [e.root.ne',e.fast.ne']

theorem ode : Solves (driven l.drive (l.drive*(l.b/l.a))) l.curve := by
  have h : l.drive*(l.b/l.a)=l.torque := by
    unfold Launch.drive Launch.b Launch.torque
    field_simp [e.real.ne']
  rw [h]
  exact l.driven_law

end Chart
end Cubic

end

/-! ## Agreement of transverse correctors in arclength and phase variables -/

section
open Spiral PhaseOrder
namespace Cubic

variable {l : Launch} {σ t b k a : ℝ} {X : ℝ → ℝ} {v : Vector4}

namespace Chart
variable (e : Chart l σ t X)
include e

theorem pack : (read l σ t X).input=Frame.pack l.drive (l.b/l.a) (l.curve (X t)) := by
  rw [State.input,Frame.pack,e.h_eq,e.v_eq,e.b_eq,Launch.drive,←Frame.root_sq]
  have h : l.a*l.P*(l.k*t)^2*(Frame.root (l.curve (X t))/t)^2=
      l.a*l.P*l.k^2*Frame.root (l.curve (X t))^2 := by
    field_simp [e.pos.ne']
  have q : -(read l σ t X).W=Frame.along (l.curve (X t)) := neg_neg _
  rw [q]
  change ![_,_,_,_,_,l.a*l.P*(l.k*t)^2*(Frame.root (l.curve (X t))/t)^2]=_
  rw [h]
  rfl

theorem cost (j : Fin 4) : (read l σ t X).cost j=Frame.cost l.drive (l.b/l.a)
    (l.curve (X t)) j := by rw [State.cost,e.pack,Frame.cost]

theorem impact : (read l σ t X).Y=(read l σ t X).i*(read l σ t X).offset := by
  rw [State.offset,State.jump,e.cost]
  have h := Frame.Jc_eq l.drive (l.b/l.a) e.mag
  rw [←Frame.root_sq,Frame.impact] at h
  change Frame.across (l.curve (X t))=
    t⁻¹*((Frame.Jc l.drive (l.curve (X t))-t⁻¹^2*(_/(Frame.root (l.curve (X t))/t)^2))/
      (Frame.root (l.curve (X t))/t))
  field_simp [e.pos.ne',e.root.ne'] at h ⊢
  linarith only [h]

theorem valid : (read l σ t X).Valid := by
  refine ⟨e.amp,e.real,?_,?_,e.impact⟩
  · rw [e.b_eq];exact e.unit
  rw [e.speed];exact e.fast

end Chart
end Cubic

end

/-! ## Amplitude and projection rates by the arclength chain rule -/

section
open Spiral PhaseOrder
namespace Cubic

variable {l : Launch} {σ t b k a : ℝ} {X : ℝ → ℝ} {v : Vector4}

namespace Chart
variable (e : Chart l σ t X)
include e

theorem amplitude (b : ℝ) : HasDerivAt (l.view σ b X).m
    (t⁻¹*(read l σ t X).dM) t := by
  have d := (Frame.dRoot e.ode e.mag).comp t e.inverse
  apply ((d.div (hasDerivAt_id' t) e.pos.ne').pow 3).congr_deriv
  rw [State.dM,e.p_eq,e.v_eq,State.m]
  simp only [Pi.div_apply,Function.comp_apply,Nat.cast_ofNat,show 3-1=2 from rfl]
  change _ = t⁻¹*(_-3*(Frame.root (l.curve (X t))/t)^3)
  field_simp [e.pos.ne',e.root.ne']
  ring

theorem along (b : ℝ) : HasDerivAt (l.view σ b X).W
    (t⁻¹*(read l σ t X).dW) t := by
  apply (((Frame.moving e.ode e.mag).dX.comp t e.inverse).neg).congr_deriv
  rw [State.dW,State.u,State.m,e.p_eq,e.h_eq,e.v_eq,e.b_eq]
  simp only [Frame.normal e.mag]
  rw [longitudinal,Launch.drive]
  change _ = t⁻¹*(-3*(l.k*t)^2*l.P*(l.a*(_^2/2)+l.b*_)*_/
    (Frame.root (l.curve (X t))/t)+3*_*(_^2/2)*Frame.across (l.curve (X t))*_/
      (Frame.root (l.curve (X t))/t)^3)
  field_simp [e.pos.ne',e.root.ne',e.real.ne']
  ring

theorem across (b : ℝ) : ContinuousAt (l.view σ b X).Y t :=
  ((Frame.moving e.ode e.mag).dY.comp t e.inverse).continuousAt

theorem jump (b : ℝ) : HasDerivAt (l.view σ b X).J (read l σ t X).dJ t := by
  apply ((Frame.dJc e.ode e.mag).comp t e.inverse).congr_deriv
  rw [State.dJ,e.cost,State.u,e.h_eq,e.k_eq,Frame.drift,←Frame.root_sq,Launch.drive]
  change (_+_)*_=3*l.k*(l.k*t)^2*l.P*l.B*(_^2/2)*_+
    3*t⁻¹^3*_*_/(Frame.root (l.curve (X t))/t)^5
  unfold Launch.b
  field_simp [e.pos.ne',e.root.ne',e.real.ne']

end Chart
end Cubic

end

/-! ## Removing the phase primitive from the actual tangent turn -/

section
open Spiral PhaseOrder
namespace Cubic

variable {l : Launch} {σ t b k a : ℝ} {X : ℝ → ℝ} {v : Vector4}

namespace Chart
variable (e : Chart l σ t X)
include e

theorem spin (b : ℝ) : HasDerivAt (l.view σ b X).L (t⁻¹*(read l σ t X).dL) t := by
  apply (((l.integral_d _).comp t e.inverse).sub (Launch.primitive_d σ b t)).congr_deriv
  rw [State.dL,State.u,State.m,e.p_eq,e.h_eq,e.G,Frame.k_eq e.mag,←e.head]
  change _=t⁻¹*(_/(Frame.root (l.curve (X t))/t)^3)
  have j := e.fast
  have g := e.root
  have w := e.pos
  field_simp [j.ne']
  unfold factor
  field_simp
  ring

/-- The abstract motion used in the comparison is the phase derivative
of the actual driven arclength solution at every regular inverse point. -/
theorem motion (b : ℝ) : (l.view σ b X).Motion l.k σ t :=
  ⟨e.pos,e.valid,e.amplitude b,e.along b,e.jump b,e.spin b⟩

end Chart
end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Chart.speed
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Chart.inverse
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Chart.ode
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Chart.cost
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Chart.valid
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Chart.amplitude
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Chart.along
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Chart.jump
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Chart.spin
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Chart.motion
