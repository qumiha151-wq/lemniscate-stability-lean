import SolitonClassification.NearMinimum.WaveRepresentatives

/-! # The effect of ambient reflection on first cuts, count and symmetry -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
namespace Mirror
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f r : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}
variable (i : e^2=1)

def frame (i : e^2=1) : Scale := ⟨1,e,zero_lt_one,i⟩

theorem valid (p : Profile) : (frame i).Valid p := by
  rcases p.normalized with h|h
  · left
    simp only [frame,one_pow,one_mul,mul_one,mul_pow,i]
    simpa only [one_mul] using h
  right
  simpa only [frame,one_pow,one_mul] using h

def act (p : Profile) := (frame i).image p (valid i p)

theorem period (p : Profile) : (act i p).c.period=p.c.period := div_one _

theorem peak (p : Profile) : (act i p).o=p.o := div_one _

theorem amplitude (p : Profile) : (act i p).A=p.A :=
  ((frame i).amplitude p (valid i p)).trans (one_mul _)

theorem unit (p : Profile) (h : p.a^2+p.b^2=1) :
    (act i p).a^2+(act i p).b^2=1 := by
  change ((1:ℝ)^4*p.a)^2+(e*1^4*p.b)^2=1
  simpa only [mul_pow,i,one_pow,one_mul,mul_one] using h

theorem turns (p : Profile) : (act i p).rotation=e*p.rotation :=
  (frame i).rotation _ _

theorem G (p : Profile) (s : ℝ) : (act i p).orbit.G s=p.orbit.G s := by
  change (1:ℝ)^4*p.a*((frame i).curve p).tangentSupport s-
    e*1^4*p.b*((frame i).curve p).normalSupport s=
    p.a*p.c.tangentSupport s-p.b*p.c.normalSupport s
  simp only [ClosedUnitFrenetCurve.normalSupport,ClosedUnitFrenetCurve.tangentSupport,
    frame,Scale.curve,one_pow,one_mul,mul_one,div_one]
  ring_nf
  simp [i]

theorem F (p : Profile) (s : ℝ) : (act i p).orbit.F s=e*p.orbit.F s := by
  rw [Profile.orbit_force,Profile.orbit_force,←ClosedUnitFrenetCurve.positionForce_eq,
    ←ClosedUnitFrenetCurve.positionForce_eq]
  exact ((frame i).force p s).trans (by simp [frame])

theorem k (p : Profile) (s : ℝ) : (act i p).c.k s=e*p.c.k s := by
  change e*1*p.c.k (1*s)=_
  rw [mul_one,one_mul]

theorem slope (p : Profile) (s : ℝ) : (act i p).c.v s=e*p.c.v s := by
  change e*1^2*p.c.v (1*s)=_
  rw [one_pow,mul_one,one_mul]

end Mirror
end Radial

end

/-! ## Reflection changes the signs and preserves the zero count -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
namespace Mirror
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f r : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}
variable (i : e^2=1)

theorem core_eq (p : Profile) : core (act i p)=core p := by
  simp only [core,head,tail,clock,Profile.arcAt,period,peak,amplitude]

theorem mark_eq (p : Profile) (x : ℝ) : NearMinimum.Mark (act i p) x ↔ NearMinimum.Mark p x := by
  rw [NearMinimum.Mark,NearMinimum.Mark,core_eq,G]

theorem reading (p : Profile) (x ε s : ℝ) :
    coord (scaled (act i p) x ε s)=e*coord (scaled p x ε s) := by
  rw [scaled,scaled,jet_eq,jet_eq,k,slope,F]
  simp [coord,rescale]
  ring

theorem unsigned (p : Profile) (x ε s : ℝ) :
    |coord (scaled (act i p) x ε s)|=|coord (scaled p x ε s)| := by
  rw [reading,abs_mul,←Real.sqrt_sq_eq_abs e,i,Real.sqrt_one,one_mul]

theorem lift_cut (c : Cut p x ε q s) : Cut (act i p) x ε q s :=
  ⟨c.pos,(unsigned i _ _ _ _).trans c.at_end,
    fun t j => (unsigned i _ _ _ _).trans_lt (c.prior t j)⟩

theorem zeros (p : Profile) (x s t : ℝ) :
    waveZeros (act i p) x s t=waveZeros p x s t := by
  have h : e≠0 := (frame i).unit
  simp only [waveZeros,period,k,mul_eq_zero,or_iff_right h]

theorem code (c : Code p q σ τ n) : Code (act i p) q (e*σ) (e*τ) n := by
  obtain ⟨x,s,t,w⟩ := c
  refine ⟨x,s,t,(mark_eq i _ _).mpr w.mark,fun _ b => w.only _ ((mark_eq i _ _).mp b),
    lift_cut i w.first,lift_cut i w.last,?_,?_,?_⟩
  · rw [reading,w.plus,mul_assoc]
  · rw [reading,w.minus,mul_assoc]
  rw [zeros,w.count]

end Mirror
end Radial

end

/-! ## Transfer sharpness and exact geometry under reflection -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
namespace Mirror
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f r : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}
variable (i : e^2=1)

theorem position (p : Profile) (s : ℝ) :
    (act i p).X s=(frame i).act (p.X s) := by
  rw [act,Scale.position,show (frame i).t=1 by rfl,one_mul]

theorem imaging (p : Profile) (s : ℝ) :
    (act i p).X s=if e=1 then p.X s else conj (p.X s) := by
  rw [position]
  rcases sq_eq_one_iff.mp i with rfl|rfl
  · simp [frame,Scale.act]
  norm_num [frame,Scale.act,Complex.ext_iff]

theorem sharp (p : Profile) : Excess.ratio (act i p)=Excess.ratio p := by
  rw [ratio_eq,ratio_eq,amplitude,period]

theorem primitive {L c : ℝ} (v : Pure.Branch L q c) (s : ℝ) (u : 0<s)
    (j : Function.Periodic (act i v.profile).X s) :
    (act i v.profile).c.period≤s := by
  have f := ((frame i).period _ _ _).mp j
  rw [show (frame i).t=1 by rfl,one_mul] at f
  rw [period]
  exact v.primitive u (fun t => by rw [←v.position,←v.position,f])

theorem mirror {L c : ℝ} (v : Pure.Branch L q c) (s : ℝ) :
    (act i v.profile).X (-s) = -conj ((act i v.profile).X s) := by
  rw [imaging,imaging,v.position,v.position,(v.parity s).2.1]
  split <;> simp

end Mirror
end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Mirror.G
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Mirror.F
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Mirror.turns
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Mirror.code
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Mirror.imaging
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Mirror.primitive
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Mirror.mirror
