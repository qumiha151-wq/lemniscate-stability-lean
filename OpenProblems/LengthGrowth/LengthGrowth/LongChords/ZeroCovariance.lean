import LengthGrowth.LongChords.ZeroPhase

/-! # Normal second moments in the stress frame -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {z₀ : ∀ n,Axis K (ρ n) (M₀ n)}

def Axis.cosine (w : Axis K ε m) (x) := w.mark x^2/2

theorem Axis.Aligned.frame {w z : Axis K ε m} (p : w.Aligned z)
    (x y t : ℝ) :
    w.root t^2*(x*w.N t+y*z.N t) =
      (x*w.raw t+y*z.raw t)*w.rate t+(y*w.raw t-x*z.raw t)*w.cosine t := by
  rcases (w.s_nn t).eq_or_lt with h|h
  · have i : w.root t=0 := by simp [Axis.root,←h]
    simp [cosine,mark,rate,i]
  have i := w.root_pos t h
  have l := w.fourth t
  simp only [Axis.raw,Axis.energy,p.same,p.moment,p.normal,p.tangent,cosine,rate,mark,bend]
  unfold Axis.square stress2 bend at l
  field_simp
  linear_combination (4*x*w.N t+4*y*w.T t)*l

namespace ModesLimit
variable (e : ModesLimit w m l)
include e

theorem plain :
    Law (fun n => (w n).weightedDensity) (fun x => m/mean*l x^4) := by
  have h := cycle.mean_pos
  apply (e.density.mul (fixed (continuous_const (y:=1/mean)))).congr
  · intro n t;field_simp
  intro t
  ring

theorem second :
    Law (fun n x => (w n).weightedDensity x*(w n).cosine x^2)
      (fun x => m/mean*l x^4/3) := by
  apply ((e.centered Modes.square).add
    (e.plain.mul (fixed (continuous_const (y:=(1/3:ℝ)))))).congr
  · intro n x;unfold Axis.signal Modes.even Axis.cosine;ring
  intro x;ring

theorem other :
    Law (fun n x => (w n).weightedDensity x*(w n).rate x^2)
      (fun x => 2*(m/mean*l x^4)/3) := by
  apply (e.plain.sub e.second).congr
  · intro n x
    rcases ((w n).s_nn x).eq_or_lt with h|h
    · have i : (w n).root x=0 := by simp [Axis.root,←h]
      simp [Axis.weightedDensity,i]
    unfold Axis.cosine
    linear_combination -(w n).weightedDensity x*((w n).level x h)
  intro x;ring

theorem diagonal (a : Slow X₀ f) (b : Slow X₁ g) :
    Law (fun n x => (w n).weightedDensity x*
      (X₀ n x*(w n).rate x+X₁ n x*(w n).cosine x)^2)
      (fun x => m/mean*l x^4/3*(2*f x^2+g x^2)) := by
  have i := e.other.mul (a.pow 2)
  have j := e.second.mul (b.pow 2)
  have h := (e.centered Modes.cross).mul (((fixed (continuous_const (y:=(2:ℝ)))).mul a).mul b)
  apply ((i.add j).add h).congr
  · intro n x;unfold Axis.signal Modes.mixed Axis.cosine;ring
  intro x;ring
end ModesLimit

end

/-! ## Covariance on paired slices in the original stress components -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {z₀ : ∀ n,Axis K (ρ n) (M₀ n)}

structure Joined (w z : ∀ n,Axis K (ρ n) (M₀ n)) (m : ℝ)
    (P₁ P₂ : ℝ → ℝ) : Prop where
  mode : ModesLimit w m (amplitude P₁ P₂)
  link : ∀ n,(w n).Aligned (z n)
  one : Slow (fun n => (w n).raw) P₁
  two : Slow (fun n => (z n).raw) P₂

def oriented (w z : Axis K ε m) (u v x : ℝ) := w.g x*(u*w.N x+v*z.N x)^2
def quadratic (m u v : ℝ) (P₁ P₂ : ℝ → ℝ) (x : ℝ) :=
  m/mean*(amplitude P₁ P₂ x)^4/3*
    (2*(u*P₁ x+v*P₂ x)^2+(v*P₁ x-u*P₂ x)^2)

namespace Joined
variable (h₀ : Joined w z₀ m P₁ P₂)
include h₀

theorem covariance (u v : ℝ) :
    Law (fun n x => oriented (w n) (z₀ n) u v x*(w n).root x^10)
      (quadratic m u v P₁ P₂) := by
  have f := fixed (continuous_const (y:=u))
  have g := fixed (continuous_const (y:=v))
  have i := (f.mul h₀.one).add (g.mul h₀.two)
  have j := (g.mul h₀.one).sub (f.mul h₀.two)
  apply (h₀.mode.diagonal i j).congr
  · intro n x
    rw [←(h₀.link n).frame]
    unfold oriented Axis.weightedDensity
    ring
  exact fun _ => rfl

theorem weight :
    Law (fun n x => (w n).g x*(w n).root x^6)
      (fun x => m/mean*(amplitude P₁ P₂ x)^4) :=
  h₀.mode.plain

end Joined
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average
namespace Visit
variable (v₁ : Visit z₁ τ μ Y₁ Y₂ σ s D)
include v₁

theorem coupled :
    ∃ w z : ∀ n,Axis (limitSize c M) (scale (k₁ n)) ((ps n).mass (σ n)),
      Joined w z (μ s) (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s) ∧
      (∀ n,(w n).cost≤D) ∧
      (∀ n,Slice (ps n) _ _ ((ps n).phys (σ n)) (z₁.X first n (σ n))
        (z₁.U first n (σ n)) (z₁.W first n (σ n)) (w n)) ∧
      (∀ n,Slice (ps n) _ _ ((ps n).phys (σ n)) (z₁.X second n (σ n))
        (z₁.U second n (σ n)) (z₁.W second n (σ n)) (z n)) := by
  choose w z r a b y using fun n => z₁.physical n (v₁.seq n)
  have d (n) := (a n).cost.ge.trans (v₁.loss n)
  have t (n) : (w n).square=xsq z₁ σ n := by
    funext x
    rw [xsq,(a n).raw,(b n).raw,(r n).square]
  refine ⟨w,z,⟨v₁.modes w d t,r,⟨fun n => (w n).craw,v₁.convergence.1.ct,?_⟩,
    ⟨fun n => (z n).craw,v₁.convergence.2.ct,?_⟩⟩,d,a,b⟩
  · rw [show (fun n => (w n).raw)=atSlice (z₁.W first) σ from funext fun n => (a n).raw.symm]
    exact v₁.convergence.1.conv.tendstoUniformlyOn
  · rw [show (fun n => (z n).raw)=atSlice (z₁.W second) σ from funext fun n => (b n).raw.symm]
    exact v₁.convergence.2.conv.tendstoUniformlyOn

end Visit

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.ModesLimit.diagonal
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.Aligned.frame
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Joined.covariance
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.coupled
