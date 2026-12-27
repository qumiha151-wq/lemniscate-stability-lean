import LengthGrowth.LongChords.NormalMoments

/-! # Normal covariance in the recovered stress frame -/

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
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}

open Average Oscillation.Rotor Oscillation.Rotor.Modes
variable {e₁ m₁ : ℕ → ℝ} {W₁ W₂ : ℝ → ℝ} {w z₀ : ∀ n,Axis c K (e₁ n) (m₁ n)}

variable {R₀ : ℝ → ℝ} {A₁ A₂ : ℕ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ}

def Axis.direction (a : Axis c K ε m) (t) := a.raw t/a.root t^2
theorem Axis.root_four (a : Axis c K ε m) (t) : a.root t^4=a.square t := by
  rw [show 4=2*2 by rfl,pow_mul,Axis.root,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (a.ps t).le]
theorem Axis.Aligned.project {a b : Axis c K ε m} (p : a.Aligned b) (x y t : ℝ) :
    x*a.N t+y*b.N t =
      (x*a.direction t+y*b.direction t)*a.sine t +
      (y*a.direction t-x*b.direction t)*a.cosine t := by
  have eq : b.root t=a.root t := by
    simp only [Axis.root,Axis.square,stress2,p.same,p.moment]
  simp only [Axis.direction,Axis.raw,Axis.energy,eq,p.same,p.moment,p.normal,p.tangent,
    Axis.sine,Axis.cosine,bend]
  have l := a.root_pos t
  have e := a.root_four t
  unfold Axis.square stress2 bend at e
  field_simp
  linear_combination (4*x*a.N t+4*y*a.T t)*e

theorem Axis.raw_deriv (a : Axis c K ε m) (t) :
    HasDerivAt a.raw (a.g t*a.f t*a.N t) t := by
  have j := a.scale
  convert! ((a.dE t).mul (a.dt t)).add ((a.dp t).mul (a.dn t)) using 1
  unfold Axis.energy
  field_simp
  ring

theorem Axis.raw_cont (a : Axis c K ε m) : Continuous a.raw :=
  (a.ce.mul a.ct).add (a.cp.mul a.cn)
theorem Axis.raw_period (a : Axis c K ε m) : Periodic a.raw := by
  intro t
  simp only [Axis.raw,Axis.energy,bend,a.pu t,a.pt t,a.momentum_loop t,a.pn t]

theorem Axis.orientation_ct (a : Axis c K ε m) : Continuous a.direction :=
  a.raw_cont.div (a.root_ct.pow 2) (fun t => pow_ne_zero _ (a.root_pos t).ne')
end Frenet
end Recovery

end

/-! ## The normal covariance in fixed coordinates -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}

open Average Oscillation.Rotor Oscillation.Rotor.Modes
variable {e₁ m₁ : ℕ → ℝ} {W₁ W₂ : ℝ → ℝ} {w z₀ : ∀ n,Axis c K (e₁ n) (m₁ n)}

variable {R₀ : ℝ → ℝ} {A₁ A₂ : ℕ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ}

def costForm (m : ℝ) (R₀ a₁ a₂ : ℝ → ℝ) (x : ℝ) :=
  density m R₀ x/3*(2*a₁ x^2+a₂ x^2)

theorem Slices.diagonal (p : Slices w m R₀) (a : Slow A₁ a₁) (b : Slow A₂ a₂) :
    Law (fun n t => (w n).g t*(A₁ n t*(w n).sine t+A₂ n t*(w n).cosine t)^2)
      (costForm m R₀ a₁ a₂) := by
  have i := p.other.mul (a.pow 2)
  have j := p.second.mul (b.pow 2)
  have h := p.cross.mul (((fixed (continuous_const (y:=(2:ℝ)))).mul a).mul b)
  apply ((i.add j).add h).congr
  · intro n x
    ring
  intro x
  unfold costForm
  ring

def parallelPart (R₀ W₁ W₂ a₁ a₂ : ℝ → ℝ) (x : ℝ) :=
  a₁ x*(W₁ x/R₀ x^2)+a₂ x*(W₂ x/R₀ x^2)
def transversePart (R₀ W₁ W₂ a₁ a₂ : ℝ → ℝ) (x : ℝ) :=
  a₂ x*(W₁ x/R₀ x^2)-a₁ x*(W₂ x/R₀ x^2)

def normalForm (m : ℝ) (R₀ W₁ W₂ a₁ a₂ : ℝ → ℝ) :=
  costForm m R₀ (parallelPart R₀ W₁ W₂ a₁ a₂) (transversePart R₀ W₁ W₂ a₁ a₂)

structure Paired (w z₀ : ∀ n, Axis c K (e₁ n) (m₁ n)) (m : ℝ) (R₀ W₁ W₂ : ℝ → ℝ) : Prop where
  sample : Slices w m R₀
  axes : ∀ n,(w n).Aligned (z₀ n)
  g : ∀ n,(z₀ n).g=(w n).g
  f : ∀ n,(z₀ n).f=(w n).f
  one : Slow (fun n => (w n).raw) W₁
  two : Slow (fun n => (z₀ n).raw) W₂

theorem Paired.normal (p : Paired w z₀ m R₀ W₁ W₂) (a : Slow A₁ a₁) (b : Slow A₂ a₂) :
    Law (fun n t => (w n).g t*(A₁ n t*(w n).N t+A₂ n t*(z₀ n).N t)^2)
      (normalForm m R₀ W₁ W₂ a₁ a₂) := by
  have r := p.sample
  have u (n x) : (w n).root x^2≠0 := pow_ne_zero _ ((w n).root_pos x).ne'
  have v (x) : R₀ x^2≠0 := pow_ne_zero _ (r.positive x).ne'
  have i := p.one.div (r.root.pow 2) u v
  have j : Slow (fun n => (z₀ n).direction) (fun x => W₂ x/R₀ x^2) := by
    have e : (fun n => (z₀ n).direction) = (fun n x => (z₀ n).raw x/(w n).root x^2) := by
      funext n x
      simp only [Axis.direction,Axis.root,Axis.square,stress2,(p.axes n).same,(p.axes n).moment]
    rw [e]
    exact p.two.div (r.root.pow 2) u v
  apply (r.diagonal ((a.mul i).add (b.mul j)) ((b.mul i).sub (a.mul j))).congr
  · intro n x
    rw [(p.axes n).project]
    rfl
  intro x
  rfl
end Frenet
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.root_four
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.Aligned.project
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.raw_deriv
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.raw_cont
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.raw_period
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.orientation_ct
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Slices.diagonal
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Paired.normal
