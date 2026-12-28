import LengthGrowth.LongChords.ZeroLever

/-! # Integration across arbitrary stress zeros -/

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

theorem drift_int (a b) : IntervalIntegrable (driftNorm P₁ P₂) volume a b :=
  (w₀.left_ac a b).intervalIntegrable_deriv.abs.add
    (w₀.right_ac a b).intervalIntegrable_deriv.abs

theorem nonneg : 0≤M := (rad_nn ..).trans (w₀.top 0)

theorem lever_ac (i : 0<r) (u a b) :
    AbsolutelyContinuousOnInterval (lever m r u f P₁ P₂) a b := by
  have j := w₀.nonneg
  apply extend_ac (g:=fun x => N (P₁ x) (P₂ x))
    (V:=fun x => 4*M*driftNorm P₁ P₂ x+M/r) (w₀.lever_ct r u) _
    ((w₀.cx.pow 2).add (w₀.cy.pow 2)) (fun _ h => lever_zero m r u f h) _ _
    (fun _ _ o => w₀.lever_interval r u o) _ a b
  · intro x
    simp only [lever,arm,Planar.rad,w₀.px x,w₀.py x,w₀.pf x]
  · exact fun x y => ((w₀.drift_int x y).const_mul _).add intervalIntegrable_const
  · intro x
    exact add_nonneg (mul_nonneg (by positivity) (drift_nn ..)) (by positivity)
  intro x y o
  filter_upwards [w₀.smooth_ae o] with z t _
  have v := w₀.lever_diff t.2.2 t.1 t.2.1 u r
  have h := load_range m r u f P₁ P₂ z
  have w (a b : ℝ) : |a|≤|a-b|+|b| := by
    simpa only [sub_add_cancel] using abs_add_le (a-b) b
  apply (w _ (loadAt m r u f P₁ P₂ z/r)).trans
  refine add_le_add (v.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (w₀.top z) (by norm_num)) (drift_nn ..))) ?_
  rw [abs_of_nonneg (div_nonneg h.1 i.le)]
  exact div_le_div_of_nonneg_right (h.2.trans (w₀.top z)) i.le

end Fiber
end Cap

end

/-! ## Absorbing the stress derivative into the small-stress energy -/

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

omit w₀ in
theorem one_young {H a : ℝ} (z : 0≤a) (v : a≤H) (r u : ℝ) :
    2*H*r*a^2*|u|≤H^5+r^2*(a*u^2) := by
  have q : H^2*a^3≤H^2*H^3 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ z v 3) (sq_nonneg _)
  have j := mul_nonneg z (sq_nonneg (H*a-r*|u|))
  rw [sub_sq,mul_pow r,sq_abs] at j
  linarith only [j,q]

omit w₀ in
theorem drift_young (j : amplitude P₁ P₂ x≤A) (r : ℝ) :
    A*r*(4*Planar.rad P₁ P₂ x*driftNorm P₁ P₂ x)≤4*A^5+2*r^2*smallDensity P₁ P₂ x := by
  have y := one_young (amp_nn ..) j r
  unfold driftNorm smallDensity gradient N
  rw [←amp_sq]
  linarith only [y (deriv P₁ x),y (deriv P₂ x)]

theorem partial_load (i : 0<r) (j : amplitude P₁ P₂ x≤A) (u : ℝ)
    (v : 0<N (P₁ x) (P₂ x)) (p : DifferentiableAt ℝ P₁ x) (q : DifferentiableAt ℝ P₂ x) :
    A*loadAt m r u f P₁ P₂ x≤A*r*deriv (lever m r u f P₁ P₂) x+
      4*A^5+2*r^2*smallDensity P₁ P₂ x := by
  have b := (amp_nn ..).trans j
  have h := (abs_le.mp (w₀.lever_diff v p q u r)).1
  have g := mul_le_mul_of_nonneg_left h (mul_nonneg b i.le)
  rw [mul_sub,show A*r*(loadAt m r u f P₁ P₂ x/r)=A*loadAt m r u f P₁ P₂ x by field_simp] at g
  linarith only [g,drift_young j r]

end Fiber
end Cap

end

/-! ## The integrated inverse-square return bound -/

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

theorem load_int (o : a≤b) (r u) : IntervalIntegrable (loadAt m r u f P₁ P₂) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le o).mpr
  have t : Measurable (loadAt m r u f P₁ P₂) :=
    ((w₀.cx.measurable.pow_const 2).div w₀.radius_ct.measurable).div
      (measurable_const.add (((w₀.mf.sub_const u).div_const (m*r)).pow_const 2))
  apply (integrableOn_const (C:=M) measure_Ioc_lt_top.ne).mono' t.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    obtain ⟨i,j⟩ := load_range m r u f P₁ P₂ x
    rw [Real.norm_eq_abs,abs_of_nonneg i]
    exact j.trans (w₀.top x)

omit w₀ in
theorem lever_top (m r u f) (j : amplitude P₁ P₂ x≤A) :
    |lever m r u f P₁ P₂ x|≤A^4*2 := by
  apply (lever_bound ..).trans
  rw [←amp_sq,←pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (amp_nn ..) j 4) (by norm_num)

theorem loaded (i : 0<r) (o : a≤b) (l : b-a≤8*r)
    (j : ∀ x∈Icc a b,amplitude P₁ P₂ x≤A) (u) :
    (∫ x in a..b,A*loadAt m r u f P₁ P₂ x) ≤
      36*r*A^5+2*r^2*(∫ x in a..b,smallDensity P₁ P₂ x) := by
  have y := w₀.lever_ac i u a b
  have h := y.intervalIntegrable_deriv.const_mul (A*r)
  have g := (w₀.amount a b).const_mul (2*r^2)
  apply le_trans (int_le_ae o ((w₀.load_int o r u).const_mul A)
    ((h.add (intervalIntegrable_const (c:=4*A^5))).add g) ?_)
  · rw [intervalIntegral.integral_add (h.add intervalIntegrable_const) g,
      intervalIntegral.integral_add h intervalIntegrable_const,intervalIntegral.integral_const,
      smul_eq_mul,intervalIntegral.integral_const_mul,y.integral_deriv_eq_sub,
      intervalIntegral.integral_const_mul]
    have p := j a (left_mem_Icc.mpr o)
    have q := j b (right_mem_Icc.mpr o)
    have z := (amp_nn ..).trans p
    have t := (abs_le.mp (lever_top m r u f p)).1
    have t' := (abs_le.mp (lever_top m r u f q)).2
    linarith only [mul_le_mul_of_nonneg_left (sub_le_sub t' t) (mul_nonneg z i.le),
      mul_le_mul_of_nonneg_right l (pow_nonneg z 5)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,w₀.smooth_ae o] with x s y
  exact w₀.partial_load i (j x (Ioc_subset_Icc_self s)) u y.2.2 y.1 y.2.1

end Fiber
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.lever_ac
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.partial_load
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.loaded
