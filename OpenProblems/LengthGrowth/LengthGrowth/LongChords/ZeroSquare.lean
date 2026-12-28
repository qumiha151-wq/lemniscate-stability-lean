import LengthGrowth.LongChords.ZeroQuadratic

/-! # Dissipation of actual slices along moving times -/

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

def liftForce (a₁ : SmoothStart p) (t : ℝ) :=
  (dataAt p t).density.pull ((path a₁).offset t) (dataAt p t).f

def fuel (a₁ : SmoothStart p) (s x : ℝ) :=
  stretch a₁ (p.phys s) x*(liftForce a₁ (p.phys s) x)^2

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average
theorem Cohort.with_burn (z₁ : Cohort ps c) (n) (l : s∈unitSeg) :
    ∃ w z : Axis (limitSize c M) (scale (k₁ n)) ((ps n).mass s),
    w.Aligned z ∧
    Slice (ps n) _ _ ((ps n).phys s) (z₁.X first n s) (z₁.U first n s) (z₁.W first n s) w ∧
    Slice (ps n) _ _ ((ps n).phys s) (z₁.X second n s) (z₁.U second n s) (z₁.W second n s) z ∧
    burn w=fuel (z₁.smooth n) s := by
  have i := (ps n).within l
  have e : (dataAt (ps n) ((ps n).phys s)).density.mass=(ps n).mass s := regularized _ i.1
  rw [←e]
  exact ⟨_,_,agree _ _ _ _ _,slice (z₁.smooth n) (z₁.base n) (z₁.small n) first i,
    slice (z₁.smooth n) (z₁.base n) (z₁.small n) second i,rfl⟩

namespace Visit
variable (v₁ : Visit z₁ τ μ Y₁ Y₂ σ s D)
include v₁
theorem charged_pair :
    ∃ w z : ∀ n,Axis (limitSize c M) (scale (k₁ n)) ((ps n).mass (σ n)),
      Joined w z (μ s) (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s) ∧
      (∀ n,(w n).cost≤D) ∧
      (∀ n,Slice (ps n) _ _ ((ps n).phys (σ n)) (z₁.X first n (σ n))
        (z₁.U first n (σ n)) (z₁.W first n (σ n)) (w n)) ∧
      (∀ n,Slice (ps n) _ _ ((ps n).phys (σ n)) (z₁.X second n (σ n))
        (z₁.U second n (σ n)) (z₁.W second n (σ n)) (z n)) ∧
      (∀ n,burn (w n)=fuel (z₁.smooth n) (σ n)) := by
  choose w z r a b y using fun n => z₁.with_burn n (v₁.seq n)
  have d (n) := (a n).cost.ge.trans (v₁.loss n)
  have t (n) : (w n).square=xsq z₁ σ n := by
    funext x
    rw [xsq,(a n).raw,(b n).raw,(r n).square]
  refine ⟨w,z,⟨v₁.modes w d t,r,⟨fun n => (w n).craw,v₁.convergence.1.ct,?_⟩,
    ⟨fun n => (z n).craw,v₁.convergence.2.ct,?_⟩⟩,d,a,b,y⟩
  · rw [show (fun n => (w n).raw)=atSlice (z₁.W first) σ from funext fun n => (a n).raw.symm]
    exact v₁.convergence.1.conv.tendstoUniformlyOn
  · rw [show (fun n => (z n).raw)=atSlice (z₁.W second) σ from funext fun n => (b n).raw.symm]
    exact v₁.convergence.2.conv.tendstoUniformlyOn

end Visit

end

/-! ## The weighted lower bound along all bounded-loss visits -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average
variable {X₀ : ℕ → ℝ → ℝ} {q : ℝ → ℝ} {B : ℝ}
theorem LowerWeight.one (P₁ P₂ : ℝ → ℝ) :
    LowerWeight (fun _ _ => 1) P₁ P₂ (fun _ => 1) :=
  ⟨fun _ => continuous_const,fun _ _ => zero_le_one,aestronglyMeasurable_const,
    Eventually.of_forall fun _ => zero_le_one,Eventually.of_forall fun _ _ _ _ l =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ => l.le⟩

def square (μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s : ℝ) :=
  cost (μ s) (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s)

namespace Visit
variable (v₁ : Visit z₁ τ μ Y₁ Y₂ σ s D)
include v₁

theorem weighted_square
    (h : LowerWeight X₀ (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s) q)
    (l : ∀ n,total (fun x => X₀ n x*fuel (z₁.smooth n) (σ n) x) ≤ B) :
    Integrable (fun x => q x*square μ Y₁ Y₂ s x) sliceVol ∧
    total (fun x => q x*square μ Y₁ Y₂ s x)≤B := by
  obtain ⟨w,z,e,_,_,_,a⟩ := v₁.charged_pair
  refine e.weighted_square v₁.regular v₁.inverse_square h ?_
  intro n
  unfold charged
  rw [a n]
  exact l n

theorem basic :
    Integrable (square μ Y₁ Y₂ s) sliceVol ∧ total (square μ Y₁ Y₂ s)≤D := by
  have d (n) : total (fun x => 1*fuel (z₁.smooth n) (σ n) x)≤D := by
    obtain ⟨w,_,_,p,_,t⟩ := z₁.with_burn n (v₁.seq n)
    simp only [one_mul,←t]
    exact p.cost.ge.trans (v₁.loss n)
  simpa only [one_mul] using v₁.weighted_square (LowerWeight.one _ _) d

theorem lower_square
    (h : LowerWeight X₀ (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s) q)
    (l : B<total (fun x => q x*square μ Y₁ Y₂ s x)) :
    ∀ᶠ n in atTop,B<total (fun x => X₀ n x*fuel (z₁.smooth n) (σ n) x) := by
  by_contra! r
  choose j d f using frequently_atTop.mp r
  have e : Tendsto j atTop atTop := tendsto_atTop_mono d tendsto_id
  exact l.not_ge ((v₁.sub e).weighted_square (h.sub e) f).2
end Visit

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cohort.with_burn
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.charged_pair
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.lower_square
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.basic
