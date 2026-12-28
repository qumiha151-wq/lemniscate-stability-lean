import LengthGrowth.LongChords.ZeroResponse

/-! # Short-return limit at differentiability points -/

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
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

variable {X Y : ℕ → ℝ → ℝ → ℝ} {j₁ : ℕ → ℕ} {σ ξ₀ : ℕ → ℝ}

variable {X₀ Y₀ : ℕ → ℝ → ℝ}

open Equation

variable {A₁ A₂ : ℝ → ℝ} {α : ℝ}

namespace Fiber
variable (w₀ : Fiber m M f g P₁ P₂)
include w₀

omit w₀
theorem ratio_limit (p : ∀ᶠ y in 𝓝 0,HasDerivAt f (g y) y)
    (q : Tendsto (fun y => g y/(2*y)) (𝓝[≠] 0) (𝓝 a)) :
    Tendsto (fun h => (f h-f 0)/h^2) (𝓝[≠] 0) (𝓝 a) := by
  obtain ⟨r,i,j⟩ := Metric.eventually_nhds_iff.mp p
  have d (x) : HasDerivAt (fun x : ℝ => x^2) (2*x) x := by
    simpa using! (hasDerivAt_id' x).pow 2
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε e
  obtain ⟨s,u,v⟩ := Metric.tendsto_nhdsWithin_nhds.mp q ε e
  refine ⟨min r s,lt_min i u,fun {h} (w : h≠0) z => ?_⟩
  have t {x} (l : dist x 0≤dist h 0) := j (l.trans_lt (lt_min_iff.mp z).1)
  have f₁ : ∃ y : ℝ,y≠0 ∧ dist y 0≤dist h 0 ∧ h^2*g y=(f h-f 0)*(2*y) := by
    rcases w.lt_or_gt with o|o
    · have h₁ (x) (b : x∈Icc h 0) : dist x 0≤dist h 0 := by
        simp only [Real.dist_eq,sub_zero,abs_of_nonpos b.2,abs_of_neg o]
        exact neg_le_neg b.1
      obtain ⟨y,b,m⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f g o
        (fun x b => (t (h₁ x b)).continuousAt.continuousWithinAt)
        (fun x b => t (h₁ x (Ioo_subset_Icc_self b))) _ (fun x => 2*x)
        (continuous_id'.pow 2).continuousOn (fun x _ => d x)
      exact ⟨y,b.2.ne,h₁ y (Ioo_subset_Icc_self b),by simp only [Pi.pow_apply] at m;linarith only [m]⟩
    have h₁ (x) (b : x∈Icc 0 h) : dist x 0≤dist h 0 := by
      simp only [Real.dist_eq,sub_zero,abs_of_nonneg b.1,abs_of_pos o]
      exact b.2
    obtain ⟨y,b,m⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f g o
      (fun x b => (t (h₁ x b)).continuousAt.continuousWithinAt)
      (fun x b => t (h₁ x (Ioo_subset_Icc_self b))) _ (fun x => 2*x)
      (continuous_id'.pow 2).continuousOn (fun x _ => d x)
    exact ⟨y,b.1.ne',h₁ y (Ioo_subset_Icc_self b),by simp only [Pi.pow_apply] at m;linarith only [m]⟩
  obtain ⟨y,b,m,n⟩ := f₁
  have c : (f h-f 0)/h^2=g y/(2*y) := by
    rw [div_eq_div_iff (by positivity) (by positivity),mul_comm (g y),n]
  rw [c]
  exact v (x:=y) b (m.trans_lt (lt_min_iff.mp z).2)

end Fiber
end Cap

end

/-! ## Derivative of a rate extended to zero length -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

variable {X Y : ℕ → ℝ → ℝ → ℝ} {j₁ : ℕ → ℕ} {σ ξ₀ : ℕ → ℝ}

variable {X₀ Y₀ : ℕ → ℝ → ℝ}

open Equation

variable {A₁ A₂ : ℝ → ℝ} {α : ℝ}

namespace Fiber
variable (w₀ : Fiber m M f g P₁ P₂)
include w₀

omit w₀
def tangentRate (m : ℝ) (f : ℝ → ℝ) (x a h : ℝ) :=
  if h=0 then a else rate m h f x

theorem tangent_rate (u : 0<m) (p : ∀ᶠ y in 𝓝 x,HasDerivAt f (m*g y) y)
    (i : HasDerivAt g a x) :
    HasDerivAt (tangentRate m f x (g x)) (a/2) 0 := by
  let F := fun h => (f (x+h)-f x)/m-h*g x
  have v : ∀ᶠ h in 𝓝 0,HasDerivAt F (g (x+h)-g x) h := by
    have y : Tendsto (fun h : ℝ => x+h) (𝓝 0) (𝓝 x) := by
      simpa using! (continuous_const.add continuous_id' (M:=ℝ) (f:=fun _ => x)).tendsto 0
    filter_upwards [y.eventually p] with h t
    have r := ((((t.comp_const_add x h).sub_const (f x)).div_const m).sub
      ((hasDerivAt_id' h).mul_const (g x)))
    simpa only [mul_div_cancel_left₀ _ u.ne',one_mul] using! r
  have j : Tendsto (fun y => (g (x+y)-g x)/(2*y)) (𝓝[≠] 0) (𝓝 (a/2)) := by
    apply (i.tendsto_slope_zero.div_const 2).congr'
    exact Eventually.of_forall fun h => by simp only [smul_eq_mul]; ring
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply (ratio_limit v j).congr'
  filter_upwards [self_mem_nhdsWithin] with h (w : h≠0)
  simp only [F,zero_add,add_zero,zero_mul,sub_self,zero_div,sub_zero,tangentRate,if_pos,
    if_neg w,rate,smul_eq_mul]
  field_simp

theorem central (p : HasDerivAt f a 0) :
    Tendsto (fun h => (f (-h)-f h)/h) (𝓝[>] 0) (𝓝 (-2*a)) := by
  have y : HasDerivAt (fun h => f (-h)-f h) (-2*a) 0 := by
    have u : HasDerivAt f a (-(0:ℝ)) := by simpa using p
    have j := (u.comp 0 (hasDerivAt_id' (0:ℝ)).neg).sub p
    simpa only [show a * -(1:ℝ)-a= -2*a by ring] using! j
  apply (y.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).congr'
  exact Eventually.of_forall fun h => by simp only [zero_add,neg_zero,sub_self,sub_zero,smul_eq_mul];ring

end Fiber
end Cap

end

/-! ## Pointwise short-return limit on the positive-stress set -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

variable {X Y : ℕ → ℝ → ℝ → ℝ} {j₁ : ℕ → ℕ} {σ ξ₀ : ℕ → ℝ}

variable {X₀ Y₀ : ℕ → ℝ → ℝ}

open Equation

variable {A₁ A₂ : ℝ → ℝ} {α : ℝ}

namespace Fiber
variable (w₀ : Fiber m M f g P₁ P₂)
include w₀

def polar (P₁ P₂ : ℝ → ℝ) (x) := invX (P₁ x) (P₂ x)
def turnSlope (k d : ℝ) (P₁ P₂ : ℝ → ℝ) (x) :=
  grad k d (polar P₁ P₂ x) (polar P₂ P₁ x)
def bend (k d : ℝ) (P₁ P₂ : ℝ → ℝ) (x) :=
  linear k d (polar P₁ P₂ x) (polar P₂ P₁ x)
    (deriv (polar P₁ P₂) x) (deriv (polar P₂ P₁) x)

omit w₀ in
theorem pol_d (v : 0<N (P₁ x) (P₂ x)) (p : DifferentiableAt ℝ P₁ x)
    (q : DifferentiableAt ℝ P₂ x) : DifferentiableAt ℝ (polar P₁ P₂) x :=
  p.div ((p.pow 2).add (q.pow 2)) v.ne'

theorem local_rate (v : 0<N (P₁ x) (P₂ x)) (p : DifferentiableAt ℝ P₁ x)
    (q : DifferentiableAt ℝ P₂ x) :
    HasDerivAt (tangentRate m f x (polar P₁ P₂ x)) (deriv (polar P₁ P₂) x/2) 0 := by
  apply tangent_rate w₀.mass _ (pol_d v p q).hasDerivAt
  have t : Continuous (magnitude P₁ P₂) := (w₀.cx.pow 2).add (w₀.cy.pow 2)
  exact ((t.tendsto x).eventually (lt_mem_nhds v)).mono fun x i => w₀.dx _ i

theorem short_test (l : 0<k) (e : 0<d)
    (v : 0<N (P₁ x) (P₂ x)) (p : DifferentiableAt ℝ P₁ x)
    (q : DifferentiableAt ℝ P₂ x) :
    Tendsto (fun h => testFn k d m h f g x) (𝓝[>] 0) (𝓝 (-bend k d P₁ P₂ x)) := by
  have h := central (dgrad l e (w₀.local_rate v p q)
    (w₀.flip.local_rate (by rw [flipN];exact v) q p))
  have t {x y a b} : -2*linear k d x y (a/2) (b/2)= -linear k d x y a b := by
    unfold linear;ring
  rw [t] at h
  have j (f : ℝ → ℝ) (h : ℝ) : rate m (-h) f x=rate m h f (x-h) := by
    rw [rate,rate,sub_add_cancel,←sub_eq_add_neg,mul_neg,div_neg,←neg_div,neg_sub]
  simp only [tangentRate,if_pos] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with h (i : 0<h)
  simp only [if_neg i.ne',if_neg (neg_ne_zero.mpr i.ne'),j]
  rfl

end Fiber
end Cap

end

/-! ## Paired convergence on a single active slice -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

variable {X Y : ℕ → ℝ → ℝ → ℝ} {j₁ : ℕ → ℕ} {σ ξ₀ : ℕ → ℝ}

variable {X₀ Y₀ : ℕ → ℝ → ℝ}

open Equation

variable {A₁ A₂ : ℝ → ℝ} {α : ℝ}

namespace Fiber
variable (w₀ : Fiber m M f g P₁ P₂)
include w₀

def recoiling (k d : ℝ) (P₁ P₂ : ℝ → ℝ) (x : ℝ) :=
  -bend k d P₁ P₂ x*direction P₁ P₂ x

def deposit (k d α : ℝ) (P₁ P₂ : ℝ → ℝ) :=
  α*(total (recoiling k d P₁ P₂)+total (recoiling k d P₂ P₁))

theorem point (l : 0<k) (e : 0<d) :
    ∀ᵐ x ∂sliceVol,Tendsto (fun r => combined k d m f g P₁ P₂ r x)
      (𝓝[>] 0) (𝓝 (log 2*recoiling k d P₁ P₂ x)) := by
  filter_upwards [w₀.smooth_ae zero_le_one] with x j
  have t : Measurable (fun h => testFn k d m h f g x) :=
    (m_gap l e w₀.mf w₀.mg measurable_id' measurable_const m).div measurable_id'
  have v := (octave_limit t (w₀.short_test l e j.2.2 j.1 j.2.1)).mul_const (direction P₁ P₂ x)
  rw [show -bend k d P₁ P₂ x*log 2*direction P₁ P₂ x=log 2*recoiling k d P₁ P₂ x by
    unfold recoiling;ring] at v
  exact v

theorem paired (l : 0<k) (e : 0<d) :
    Tendsto (fun r => total (combined k d m f g P₁ P₂ r)) (𝓝[>] 0)
      (𝓝 (log 2*total (recoiling k d P₁ P₂))) := by
  rw [←total_scale]
  exact (w₀.tame l e).pass (w₀.point l e)

theorem response_limit (l : 0<k) (e : 0<d) (α : ℝ) :
    Tendsto (fun r => logInt r (2*r) (response k d m α f g P₁ P₂)) (𝓝[>] 0)
      (𝓝 (deposit k d α P₁ P₂*log 2)) := by
  have y := ((w₀.paired l e).add (w₀.flip.paired l e)).const_mul α
  rw [←mul_add,show α*(log 2*(total (recoiling k d P₁ P₂)+total (recoiling k d P₂ P₁)))=
    deposit k d α P₁ P₂*log 2 by unfold deposit; ring] at y
  apply y.congr'
  filter_upwards [self_mem_nhdsWithin] with r i
  exact (w₀.response_eq l e i α).symm

end Fiber
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.ratio_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.tangent_rate
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.central
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.short_test
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.response_limit
