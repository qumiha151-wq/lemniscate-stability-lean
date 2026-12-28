import LengthGrowth.LongChords.ZeroWindows

/-! # A weighted square estimate for the dyadic average -/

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
theorem weighted_sq (p : 0<r) (j : 0≤A)
    (u : IntervalIntegrable f volume r (2*r)) (v : IntervalIntegrable g volume r (2*r))
    (o : ∀ h∈Icc r (2*r), A*f h^2≤g h) :
    A*(∫ h in r..2*r,f h)^2≤r*(∫ h in r..2*r,g h) := by
  let P := ∫ h in r..2*r,f h
  have a := u.const_mul (2*A*r*P)
  have b := v.const_mul (r^2)
  have h := intervalIntegral.integral_mono_on (octave p).ord
    (a.sub (intervalIntegrable_const (c:=A*P^2))) b (fun x i => by
      change 2*A*r*P*f x-A*P^2≤r^2*g x
      linarith only [mul_le_mul_of_nonneg_left (o x i) (sq_nonneg r),
        mul_nonneg j (sq_nonneg (r*f x-P))])
  rw [intervalIntegral.integral_sub a intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  apply le_of_mul_le_mul_left _ p
  unfold P at h
  linarith only [h]

def sample (k d m : ℝ) (f g : ℝ → ℝ) (x h : ℝ) := testFn k d m h f g x/h

def panel (k d m : ℝ) (f g : ℝ → ℝ) (r x : ℝ) :=
  ∫ h in r..2*r,sample k d m f g x h

theorem sample_range (l : 0<k) (e : 0<d) (p : 0<r) (i : r≤h) (m f g x) :
    |sample k d m f g x h|≤(1/k/d+1/k/d)/r^2 := by
  have v := p.trans_le i
  rw [sample,testFn,Balance.adj,div_div,abs_div,abs_mul,abs_of_pos v,pow_two]
  apply le_trans (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos p p)
    (mul_self_le_mul_self p.le i))
  apply div_le_div_of_nonneg_right _ (mul_nonneg p.le p.le)
  exact (abs_sub _ _).trans (add_le_add (grad_cap l e _ _) (grad_cap l e _ _))

theorem sample_m (l : 0<k) (e : 0<d) (p : Measurable f) (q : Measurable g) (m) :
    Measurable (Function.uncurry (sample k d m f g)) :=
  ((m_gap l e p q measurable_snd measurable_fst m).div measurable_snd).div measurable_snd

theorem panel_m (l : 0<k) (e : 0<d) (p : Measurable f) (q : Measurable g) (i : 0<r) (m) :
    Measurable (panel k d m f g r) := by
  unfold panel
  simp only [intervalIntegral.integral_of_le (octave i).ord]
  exact (sample_m l e p q m).stronglyMeasurable.integral_prod_right.measurable

end Fiber
end Cap

end

/-! ## Pointwise square of the averaged difference -/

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

theorem sample_int (l : 0<k) (e : 0<d) (p : 0<r) (x) :
    IntervalIntegrable (sample k d m f g x) volume r (2*r) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (octave p).ord).mpr
  have t : Measurable (sample k d m f g x) :=
    (sample_m l e w₀.mf w₀.mg m).of_uncurry_left
  apply (integrableOn_const (C:=(1/k/d+1/k/d)/r^2)
    measure_Ioc_lt_top.ne).mono' t.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with h i
  rw [Real.norm_eq_abs]; exact sample_range l e p i.1.le _ _ _ _

theorem panel_sq (l : 0<k) (e : 0<d) (p : 0<r) (x) :
    amplitude P₁ P₂ x^3*panel k d m f g r x^2≤front k d m f g P₁ P₂ (2*r) x/r^3 := by
  let Q := piece k d m f g P₁ P₂
  have a : IntervalIntegrable (fun h => Q (x-h) x) volume r (2*r) :=
    w₀.piece_int l e (measurable_const.sub measurable_id') measurable_const _ _
  have b : IntervalIntegrable (fun h => Q (x+h) x) volume r (2*r) :=
    w₀.piece_int l e (measurable_const.add measurable_id') measurable_const _ _
  have z (h) (i : h∈Icc r (2*r)) :
      r^4*amplitude P₁ P₂ x^3*sample k d m f g x h^2≤Q (x-h) x+Q (x+h) x := by
    have j := p.trans_le i.1
    have u := amp_nn P₁ P₂ x
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le i.1 4) (pow_nonneg u 3))
      (sq_nonneg _)) ?_
    apply le_trans _ (by_both j k d m f g P₁ P₂ x)
    rw [sample,testFn,Balance.adj,gapForce]
    exact le_of_eq (by field_simp)
  have t := weighted_sq p (mul_nonneg (pow_nonneg p.le 4) (pow_nonneg (amp_nn ..) 3))
    (w₀.sample_int l e p x) (a.add b) z
  have g := t.trans (mul_le_mul_of_nonneg_left (w₀.front_sum l e p x) p.le)
  rw [le_div_iff₀ (by positivity),panel]
  apply le_of_mul_le_mul_left _ p
  linarith only [g]

end Fiber
end Cap

end

/-! ## A uniform weighted square estimate on each active slice -/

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

def normPanel (k d m : ℝ) (f g P₁ P₂ : ℝ → ℝ) (r x : ℝ) :=
  amplitude P₁ P₂ x^3*panel k d m f g r x^2

theorem panel_bound (l : 0<k) (e : 0<d) (p : 0<r) :
    Integrable (normPanel k d m f g P₁ P₂ r) sliceVol ∧
    total (normPanel k d m f g P₁ P₂ r)≤8*windowK M k d*total (smallDensity P₁ P₂) := by
  have j : Integrable (fun x => front k d m f g P₁ P₂ (2*r) x/r^3) sliceVol :=
    ((w₀.reverse l e (show 0<2*r by positivity)).1.1).div_const _
  have h : Measurable (normPanel k d m f g P₁ P₂ r) :=
    (w₀.radius_ct.sqrt.measurable.pow_const 3).mul ((panel_m l e w₀.mf w₀.mg p m).pow_const 2)
  have y : Integrable (normPanel k d m f g P₁ P₂ r) sliceVol := by
    apply j.mono' h.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤normPanel k d m f g P₁ P₂ r x from
      mul_nonneg (pow_nonneg (amp_nn ..) _) (sq_nonneg _))]
    exact w₀.panel_sq l e p x
  refine ⟨y,?_⟩
  have v := integral_mono y j (fun x => w₀.panel_sq l e p x)
  rw [integral_div] at v
  simp only [total,intervalIntegral.integral_of_le zero_le_one]
  apply v.trans
  rw [div_le_iff₀ (by positivity)]
  have u := w₀.windows l e p
  simp only [total,intervalIntegral.integral_of_le zero_le_one] at u
  exact u.trans_eq (by ring)

end Fiber
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.sample_m
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.panel_m
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.panel_sq
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.panel_bound
