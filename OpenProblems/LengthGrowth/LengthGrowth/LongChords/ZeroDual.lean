import LengthGrowth.LongChords.ZeroSpatial

/-! # Radial and transverse dual tests on small arcs -/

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

variable {G : ℝ → ℝ} {j : ℕ → ℕ}

theorem Axis.change (w : Axis K ε m) (a b : ℝ) :
    (∫ x in a..b,w.g x*w.f x*w.N x)=w.raw b-w.raw a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=w.raw)
    (fun x _ => w.dw x) (((w.cg.mul w.df.continuous).mul w.cn).intervalIntegrable _ _)

theorem Axis.Aligned.dual {w z : Axis K ε m} (e : w.Aligned z)
    (u v) (o : a≤b) (h : Continuous q) (r : 0≤k)
    (l : ∀ x∈Icc a b,k≤q x) :
    k*(2*(u*(w.raw b-w.raw a)+v*(z.raw b-z.raw a))-
        (∫ x in a..b,oriented w z u v x)) ≤ ∫ x in a..b,q x*burn w x := by
  let B (t : Axis K ε m) := fun x => t.g x*t.f x*t.N x
  have c (t : Axis K ε m) : Continuous (B t) := (t.cg.mul t.df.continuous).mul t.cn
  have d : Continuous (oriented w z u v) := w.cg.mul
    (((continuous_const.mul w.cn).add (continuous_const.mul z.cn)).pow 2)
  have f : Continuous (fun x => u*B w x) := continuous_const.mul (c w)
  have g : Continuous (fun x => v*B z x) := continuous_const.mul (c z)
  have i : Continuous (fun x => 2*(u*B w x+v*B z x)) := continuous_const.mul (f.add g)
  have y (t : Axis K ε m) : t.raw b-t.raw a=(∫ x in a..b,B t x) := (t.change a b).symm
  rw [y,y,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add (f.intervalIntegrable a b) (g.intervalIntegrable a b),
    ←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub (i.intervalIntegrable a b) (d.intervalIntegrable a b),
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on o
    (((i.sub d).intervalIntegrable a b).const_mul k)
    ((h.mul w.continuous_cost).intervalIntegrable a b)
  intro x t
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (l x t) (burn_nn _ _))
  apply mul_le_mul_of_nonneg_left _ r
  dsimp only [B,Pi.sub_apply,oriented,burn]
  rw [e.arc,e.force]
  linarith only [mul_nonneg (w.pg' x).le (sq_nonneg (w.f x-(u*w.N x+v*z.N x)))]

end

/-! ## Dual estimate on positive-stress intervals -/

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

variable {G : ℝ → ℝ} {j : ℕ → ℕ}

def charged (w : Axis K ε m) (q : ℝ → ℝ) (x) := q x*burn w x

namespace Joined
variable (e : Joined w z₀ m P₁ P₂)
variable (d₀ : Distribution (fun n => charged (w n) (X₀ n)) G j)
include e d₀

theorem dual (c₁ : ∀ n,Continuous (X₀ n)) (i : a∈unitSeg) (l : b∈unitSeg) (o : a≤b)
    (u v : ℝ) (r : 0≤k) (q : ∀ᶠ n in atTop,∀ x∈Icc a b,k≤X₀ n x)
    (p : ∀ x∈Icc a b,0<N (P₁ x) (P₂ x)) :
    k*(2*(u*(P₁ b-P₁ a)+v*(P₂ b-P₂ a))-(∫ x in a..b,tensor m u v P₁ P₂ x)) ≤ G b-G a := by
  let A := ∫ x in a..b,tensor m u v P₁ P₂ x
  have y : Continuous fun x => k*(2*(u*(P₁ b-P₁ a)+v*(P₂ b-P₂ a))-x) :=
    continuous_const.mul (continuous_const.sub continuous_id)
  apply le_of_tendsto (y.continuousWithinAt (x:=A) (s:=Ioi A))
  filter_upwards [self_mem_nhdsWithin] with B g
  have s := d₀.indices.tendsto_atTop
  have d := ((e.one.uniform.tendsto_at l).comp s).sub ((e.one.uniform.tendsto_at i).comp s)
  have f := ((e.two.uniform.tendsto_at l).comp s).sub ((e.two.uniform.tendsto_at i).comp s)
  have w₁ := ((((d.const_mul u).add (f.const_mul v)).const_mul 2).sub_const B).const_mul k
  apply le_of_tendsto_of_tendsto w₁ (d₀.inc a i b l)
  filter_upwards [s.eventually q,s.eventually (e.tensor_bound (u:=u) (v:=v) i l o p
    (show A<B from g))] with n j₁ k₁
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl k₁) r)
    ((e.link (j n)).dual u v o (c₁ _) r j₁)
end Joined

end

/-! ## Differentiation of the interval estimate -/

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

variable {G : ℝ → ℝ} {j : ℕ → ℕ}


def Below (F : ℕ → ℝ → ℝ) (x k : ℝ) :=
  ∀ᶠ y in 𝓝[>] x,∀ᶠ n in atTop,∀ t∈Icc x y,k≤F n t

namespace Joined
variable (e : Joined w z₀ m P₁ P₂)
variable (d₀ : Distribution (fun n => charged (w n) (X₀ n)) G j)
include e d₀

theorem point (c₁ : ∀ n,Continuous (X₀ n)) (i : x∈Ioo 0 1) (p : 0<N (P₁ x) (P₂ x))
    (a : DifferentiableAt ℝ P₁ x) (b : DifferentiableAt ℝ P₂ x)
    (l : DifferentiableAt ℝ G x) (r : 0≤k) (q : Below X₀ x k) (u v : ℝ) :
    k*(2*(u*deriv P₁ x+v*deriv P₂ x)-tensor m u v P₁ P₂ x) ≤ deriv G x := by
  have y : Measurable (tensor m u v P₁ P₂) := (e.covariance u v).lim.measurable.div (e.mode.root.lim.pow 10).measurable
  have w₀ := intervalIntegral.integral_hasDerivAt_right (a:=x) IntervalIntegrable.refl
    y.stronglyMeasurable.stronglyMeasurableAtFilter (e.tensor_ct p u v)
  have s := (hasDerivAt_iff_tendsto_slope.mp a.hasDerivAt).mono_left (nhdsGT_le_nhdsNE x)
  have t := (hasDerivAt_iff_tendsto_slope.mp b.hasDerivAt).mono_left (nhdsGT_le_nhdsNE x)
  have g := (hasDerivAt_iff_tendsto_slope.mp w₀).mono_left (nhdsGT_le_nhdsNE x)
  have f := (hasDerivAt_iff_tendsto_slope.mp l.hasDerivAt).mono_left (nhdsGT_le_nhdsNE x)
  have z : Continuous fun t => N (P₁ t) (P₂ t) := (e.one.lim.pow 2).add (e.two.lim.pow 2)
  obtain ⟨L,H,h₁,h₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (z.continuousAt (x:=x) (lt_mem_nhds p))
  apply le_of_tendsto_of_tendsto
    (((((s.const_mul u).add (t.const_mul v)).const_mul 2).sub g).const_mul k) f
  filter_upwards [q,Ioo_mem_nhdsGT h₁.2,Ioo_mem_nhdsGT i.2] with b q₁ r₁ t₁
  have z₁ := e.dual d₀ c₁ (Ioo_subset_Icc_self i)
    ⟨i.1.le.trans t₁.1.le,t₁.2.le⟩ t₁.1.le u v r q₁
    (fun t k₁ => h₂ ⟨h₁.1.trans_le k₁.1,k₁.2.trans_lt r₁.2⟩)
  simp only [slope_def_field,intervalIntegral.integral_same,sub_zero]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right z₁ (sub_nonneg.mpr t₁.1.le))
  ring
end Joined

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.Aligned.dual
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Joined.dual
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Joined.point
