import LengthGrowth.LongChords.ZeroPayment

/-! # Physical loss and the exact change of variables -/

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
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average

variable {J : ℕ → ℝ → ℝ} {f g b₀ : ℝ → ℝ} {B : ℝ} {S : Set ℝ}

variable {ψ : ℝ → ℝ} {δ : ℝ}

def sampleCost (a₀ : Sample P ε) (ψ : ℝ → ℝ) :=
  prim (fun x => ψ (√(stress2 a₀.u a₀.p x))*(a₀.ρ x*a₀.f x^2)) P

theorem sampled {a₀ : Sample P ε} (l : a₀.Component) (h : Size a₀ K) (ξ)
    (d : Continuous ψ) :
    total (fun x => ψ (√((axis l h ξ).square x))*burn (axis l h ξ) x)=sampleCost a₀ ψ := by
  have i : Continuous (fun x => ψ (√(stress2 a₀.u a₀.p x))*(a₀.ρ x*a₀.f x^2)) :=
    (d.comp ((((a₀.cu.pow 2).div_const _).pow 2).add (a₀.cp.pow 2)).sqrt).mul
      (a₀.cr.mul (a₀.df.continuous.pow 2))
  have j : Function.Periodic (fun x => ψ (√(stress2 a₀.u a₀.p x))*(a₀.ρ x*a₀.f x^2)) P :=
    fun x => by simp only [stress2,bend,a₀.pr x,a₀.pu x,a₀.pp x,a₀.pf x]
  rw [sampleCost,←a₀.density.pull_total ξ i j]
  congr 1
  funext y
  simp only [axis,Axis.square,burn,Sample.arcSpeed,Density.pull,stress2,bend]
  ring

def physicalLoss (p : Flow T K M) (ψ : ℝ → ℝ) (t : ℝ) := sampleCost (dataAt p t) ψ

theorem physical_loss_eq (p : Flow T K M) (ψ : ℝ → ℝ) (i : 0≤t) :
    physicalLoss p ψ t = ∫ x in 0..p.shape.period,
      ψ (‖stress (p.shape.position t) x‖/K^2)*
      (speed (p.shape.position t) x/K*(force (p.shape.position t) x/K)^2) := by
  apply intervalIntegral.integral_congr
  intro x _
  let r := curveAt p t
  have a : r.position=p.shape.position t := by
    change p.shape.position (max 0 _)=_
    rw [max_eq_right i]
  dsimp only
  rw [←a,←Geometry.radius r p.zoom]
  rfl

theorem physical_ct (a₁ : SmoothStart p) (d : Continuous ψ) :
    Continuous (physicalLoss p ψ) := by
  have h := Cubic.joint a₁ first
  have u : Continuous (fun z : ℝ×ℝ =>
      ψ (√(stress2 (dataAt p z.1).u (dataAt p z.1).p z.2))*
      ((dataAt p z.1).ρ z.2*(dataAt p z.1).f z.2^2)) :=
    (d.comp ((((h.cu.pow 2).div_const _).pow 2).add (h.cp.pow 2)).sqrt).mul
      (h.cr.mul (h.cf.pow 2))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun s x => ψ (√(stress2 (dataAt p s).u (dataAt p s).p x))*
      ((dataAt p s).ρ x*(dataAt p s).f x^2)) u 0 p.shape.period

end

/-! ## Reading a stress weight on finite curves -/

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

variable {J : ℕ → ℝ → ℝ} {f g b₀ : ℝ → ℝ} {B : ℝ} {S : Set ℝ}

variable {ψ : ℝ → ℝ} {δ : ℝ}

def stressWeight (z₁ : Cohort ps c) (ψ : ℝ → ℝ) (n : ℕ) (s x : ℝ) :=
  ψ (rad (z₁.W first n s) (z₁.W second n s) x)

def weightAt (μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (s x : ℝ) :=
  ψ (rad (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s) x)

def clockLoss (p : Flow T K M) (ψ : ℝ → ℝ) (s : ℝ) := p.alpha s*physicalLoss p ψ (p.phys s)

theorem Cohort.stress_charge (z₁ : Cohort ps c) (n) (i : s∈unitSeg) (d : Continuous ψ) :
    chargeAt (z₁.smooth n) (stressWeight z₁ ψ n s) s=clockLoss (ps n) ψ s := by
  have y := (ps n).within i
  let F := atTime (z₁.smooth n) (z₁.base n) (z₁.small n) first y
  let G := atTime (z₁.smooth n) (z₁.base n) (z₁.small n) second y
  have l : F.Aligned G := agree _ _ _ _ _
  have f : z₁.W first n s=F.raw :=
    (slice (z₁.smooth n) (z₁.base n) (z₁.small n) first y).raw
  have g : z₁.W second n s=G.raw :=
    (slice (z₁.smooth n) (z₁.base n) (z₁.small n) second y).raw
  have h : stressWeight z₁ ψ n s=fun x => ψ (√(F.square x)) := by
    funext x
    rw [stressWeight,f,g,←l.square]
    rfl
  rw [chargeAt,h,clockLoss,mul_comm]
  exact congrArg ((ps n).alpha s * ·) (sampled (lane (ps n) first ((ps n).phys s)) _ _ d)

theorem clock_loss_ct (a₁ : SmoothStart p) (d : Continuous ψ) : ContinuousOn (clockLoss p ψ) unitSeg :=
  p.alpha_ct.mul ((physical_ct a₁ d).comp_continuousOn p.lipschitz.1.continuousOn)

theorem clock_loss_eq (a₁ : SmoothStart p) (d : Continuous ψ) :
    (∫ s,clockLoss p ψ s ∂clockVol)=∫ t in 0..T,physicalLoss p ψ t := by
  have h := Equation.clock_primitive p (physical_ct a₁ d) (right_mem_Icc.mpr zero_le_one)
  rw [p.last,prim,intervalIntegral.integral_of_le zero_le_one] at h
  exact h

theorem clock_loss_nn (p : Flow T K M) (t : ∀ x,0≤ψ x) (s) :
    0≤clockLoss p ψ s := by
  apply mul_nonneg (p.speed_bounds s).1
  apply intervalIntegral.integral_nonneg p.shape.period_pos.le
  intro x _
  exact mul_nonneg (t _) (mul_nonneg ((dataAt p (p.phys s)).speed _).le (sq_nonneg _))

end

/-! ## Verification of weights on the actual stress sequence -/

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

variable {J : ℕ → ℝ → ℝ} {f g b₀ : ℝ → ℝ} {B : ℝ} {S : Set ℝ}

variable {ψ : ℝ → ℝ} {δ : ℝ}

theorem below_of_slow (h : Slow J f) (t : x∈Ioo 0 1) (r : k<f x) :
    Below J x k := by
  obtain ⟨a,l,u⟩ := exists_between r
  obtain ⟨b,c,i,j⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.lim.continuousAt (x:=x) (lt_mem_nhds u))
  filter_upwards [Ioo_mem_nhdsGT i.2,Ioo_mem_nhdsGT t.2] with y p q
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.uniform _ (sub_pos.mpr l)] with n v z m
  have e : a<f z := j (show z∈Ioo b c from ⟨i.1.trans_le m.1,m.2.trans_lt p.2⟩)
  have d := v z ⟨t.1.le.trans m.1,m.2.trans q.2.le⟩
  rw [Real.dist_eq] at d
  linarith only [e,(abs_lt.mp d).2]

theorem Visit.test (a : Visit z₁ τ μ Y₁ Y₂ σ s D) (d : Continuous ψ) (t : ∀ x,0≤ψ x) :
    LowerWeight (atSlice (stressWeight z₁ ψ) σ)
      (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s) (weightAt μ Y₁ Y₂ ψ s) := by
  obtain ⟨w,z,h,_,l,r⟩ := a.coupled
  have j : Slow (atSlice (stressWeight z₁ ψ) σ) (weightAt μ Y₁ Y₂ ψ s) := by
    let v := ((h.one.pow 2).add (h.two.pow 2)).sqrt
    have u : atSlice (stressWeight z₁ ψ) σ = fun n x => ψ (rad (w n).raw (z n).raw x) := by
      funext n x;rw [atSlice,stressWeight,(l n).raw,(r n).raw]
    rw [u]
    refine ⟨fun n => d.comp (v.ct n),d.comp v.lim,?_⟩
    exact uniform_test (d.comp v.lim).continuousOn (fun x i _ p q _ k =>
      d.continuousAt.tendsto.comp (v.read i p q k))
  exact ⟨j.ct,fun _ _ => t _,j.lim.aestronglyMeasurable,Eventually.of_forall fun _ => t _,
    slice_open.mono fun _ i _ _ _ b => below_of_slow j i b⟩

theorem Limit.stress_payment (e : Limit z₁ τ μ Y₁ Y₂) (d : Continuous ψ) (t : ∀ x,0≤ψ x) :
    Payment z₁ τ μ Y₁ Y₂ (weightAt μ Y₁ Y₂ ψ) (stressWeight z₁ ψ)
      (fun n => clockLoss (ps n) ψ) := by
  refine ⟨fun n => ((clock_loss_ct (z₁.smooth n) d).intervalIntegrable_of_Icc zero_le_one).1,
    ?_,e.rad_version.map d.measurable,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s i n
    exact ⟨clock_loss_nn _ t _,(z₁.stress_charge n (Ioc_subset_Icc_self i) d).le⟩
  exact Eventually.of_forall fun _ _ _ _ _ v => v.test d t

theorem Limit.stress_integral (e : Limit z₁ τ μ Y₁ Y₂) (d : Continuous ψ) (t : ∀ x,0≤ψ x)
    (l : ∀ n,(∫ s in 0..T,physicalLoss (ps n) ψ s)≤B) :
    Integrable (fun s => item μ Y₁ Y₂ (weightAt μ Y₁ Y₂ ψ) s*deriv τ s) clockVol ∧
    (∫ s,item μ Y₁ Y₂ (weightAt μ Y₁ Y₂ ψ) s*deriv τ s ∂clockVol)≤B :=
  (e.stress_payment d t).full e (fun n => (clock_loss_eq (z₁.smooth n) d).le.trans (l n))

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.sampled
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.physical_loss_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.physical_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cohort.stress_charge
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.clock_loss_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.test
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Limit.stress_integral
