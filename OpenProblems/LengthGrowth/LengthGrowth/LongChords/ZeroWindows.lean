import LengthGrowth.LongChords.ZeroWindowBound

/-! # Averaging the sliding return windows -/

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

def spanInt (f : ℝ → ℝ) (r z : ℝ) := ∫ x in (z-r)..(z+r),f x

theorem slide_avg (p : Periodic f) (q : ∀ a b,IntervalIntegrable f volume a b) (r : ℝ) :
    Continuous (spanInt f r) ∧ total (spanInt f r) = 2*r*total f := by
  let g := fun x => prim f x-x*total f
  have h : Continuous g := (intervalIntegral.continuous_primitive q 0).sub
    (continuous_id'.mul continuous_const)
  have v : Periodic g := by
    intro x
    unfold g prim
    rw [←intervalIntegral.integral_add_adjacent_intervals (q 0 x) (q x (x+1)),
      p.intervalIntegral_add_eq x 0,zero_add,total]
    ring
  have y : spanInt f r=(fun z => g (z+r)-g (z+ -r)+2*r*total f) := by
    ext z
    rw [spanInt,←intervalIntegral.integral_interval_sub_left (q 0 (z+r)) (q 0 (z-r))]
    unfold g prim
    rw [←sub_eq_add_neg];ring
  have i₁ := h.comp (continuous_id'.add (continuous_const (y:=r)))
  have i₂ := h.comp (continuous_id'.add (continuous_const (y:=-r)))
  rw [y]
  refine ⟨(i₁.sub i₂).add continuous_const,?_⟩
  have t₁ := i₁.intervalIntegrable 0 1 (μ:=volume)
  have t₂ := i₂.intervalIntegrable 0 1 (μ:=volume)
  simp only [Function.comp_def,Pi.add_apply] at t₁ t₂
  rw [total,intervalIntegral.integral_add (t₁.sub t₂) intervalIntegrable_const,
    intervalIntegral.integral_sub t₁ t₂]
  change total (fun z => g (z+r))-total (fun z => g (z+ -r))+total (fun _ => 2*r*total f)=_
  rw [total_shift v,total_shift v,total_const,sub_self,zero_add]

theorem box_swap (o : a≤b) (q : Measurable (Function.uncurry H)) (z : ∀ x y,|H x y|≤B) :
    IntervalIntegrable (fun x => ∫ y in a..b,H x y) volume 0 1 ∧
    total (fun x => ∫ y in a..b,H x y)=(∫ y in a..b,total (fun x => H x y)) := by
  have h : Integrable (Function.uncurry H) (sliceVol.prod (volume.restrict (Ioc a b))) := by
    apply (integrable_const B).mono' q.aestronglyMeasurable
    exact Eventually.of_forall fun _ => by rw [Real.norm_eq_abs];exact z _ _
  simp only [total,intervalIntegral.integral_of_le o,intervalIntegral.integral_of_le zero_le_one]
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h.integral_prod_left,
    integral_integral_swap h⟩
end Cap

end

/-! ## Recenter the integral at the other end of the chord -/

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

theorem piece_repeat (k d z x) :
    piece k d m f g P₁ P₂ (z+1) (x+1)=piece k d m f g P₁ P₂ z x := by
  simp only [piece,turn,amplitude,Planar.rad,w₀.px x,w₀.py x,w₀.pf x,w₀.pg x,w₀.pf z,w₀.pg z,
    add_sub_add_right_eq_sub,gapForce,force,rate,
    show x+1-|x-z|=x-|x-z|+1 by ring,show x+1+|x-z|=x+|x-z|+1 by ring,
    show x-|x-z|+1+|x-z|=x+1 by ring,sub_add_cancel,w₀.pf _,w₀.pg _]

def front (k d m : ℝ) (f g P₁ P₂ : ℝ → ℝ) (r x : ℝ) :=
  ∫ z in (x-r)..(x+r),piece k d m f g P₁ P₂ z x

def rear (k d m : ℝ) (f g P₁ P₂ : ℝ → ℝ) (r z : ℝ) :=
  ∫ x in (z-r)..(z+r),piece k d m f g P₁ P₂ z x

theorem reverse (l : 0<k) (e : 0<d) (p : 0<r) :
    IntervalIntegrable (front k d m f g P₁ P₂ r) volume 0 1 ∧
    IntervalIntegrable (rear k d m f g P₁ P₂ r) volume 0 1 ∧
    total (front k d m f g P₁ P₂ r)=total (rear k d m f g P₁ P₂ r) := by
  let Q := piece k d m f g P₁ P₂
  have u (z x) : |Q z x|≤uniformK M k d := by
    rw [abs_of_nonneg (piece_nn ..)]
    exact w₀.piece_cap l e _ _
  have o : -r≤r := by linarith
  have a := box_swap (H:=fun x h => Q (x+h) x) o
    (w₀.m_piece l e (measurable_fst.add measurable_snd) measurable_fst) (fun _ _ => u _ _)
  have b := box_swap (H:=fun z h => Q z (z-h)) o
    (w₀.m_piece l e measurable_fst (measurable_fst.sub measurable_snd)) (fun _ _ => u _ _)
  have c : front k d m f g P₁ P₂ r=(fun x => ∫ h in -r..r,Q (x+h) x) := by
    ext x
    rw [intervalIntegral.integral_comp_add_left (fun z => Q z x),←sub_eq_add_neg]; rfl
  have y : rear k d m f g P₁ P₂ r=(fun z => ∫ h in -r..r,Q z (z-h)) := by
    ext z
    rw [intervalIntegral.integral_comp_sub_left (Q z),sub_neg_eq_add]; rfl
  rw [c,y,a.2,b.2]
  refine ⟨a.1,b.1,intervalIntegral.integral_congr fun h _ => ?_⟩
  have s : Periodic (fun z => Q z (z-h)) := by
    intro z
    dsimp only
    rw [show z+1-h=z-h+1 by ring];exact w₀.piece_repeat ..
  simpa only [add_sub_cancel_right] using total_shift s h

end Fiber
end Cap

end

/-! ## Uniform integrated cost of the sliding windows -/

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

theorem windows (l : 0<k) (e : 0<d) (p : 0<r) :
    total (front k d m f g P₁ P₂ (2*r))≤
      8*windowK M k d*r^3*total (smallDensity P₁ P₂) := by
  obtain ⟨_,i,j⟩ := w₀.reverse l e (show 0<2*r by positivity)
  obtain ⟨h,u⟩ := slide_avg w₀.per w₀.amount (4*r)
  rw [j]
  apply le_trans (intervalIntegral.integral_mono_on zero_le_one i
    ((h.intervalIntegrable _ _).const_mul (windowK M k d*r^2)) (fun z _ => w₀.window l e p z))
  change total (fun z => windowK M k d*r^2*spanInt (smallDensity P₁ P₂) (4*r) z)≤_
  rw [total_scale,u];exact le_of_eq (by ring)

theorem front_sum (l : 0<k) (e : 0<d) (p : 0<r) (x : ℝ) :
    (∫ h in r..2*r,piece k d m f g P₁ P₂ (x-h) x+piece k d m f g P₁ P₂ (x+h) x)≤
      front k d m f g P₁ P₂ (2*r) x := by
  let Q := fun z => piece k d m f g P₁ P₂ z x
  have y (a b) : IntervalIntegrable Q volume a b :=
    w₀.piece_int l e measurable_id' measurable_const a b
  have v (a b) : IntervalIntegrable (fun h => Q (x-h)) volume a b := w₀.piece_int l e (measurable_const (a:=x) |>.sub measurable_id') (measurable_const (a:=x)) a b
  have u (a b) : IntervalIntegrable (fun h => Q (x+h)) volume a b := w₀.piece_int l e (measurable_const (a:=x) |>.add measurable_id') (measurable_const (a:=x)) a b
  change (∫ h in r..2*r,Q (x-h)+Q (x+h))≤∫ z in (x-2*r)..(x+2*r),Q z
  have w : ∀ᵐ z : ℝ,0≤Q z := Eventually.of_forall fun _ => piece_nn ..
  rw [intervalIntegral.integral_add (v r (2*r)) (u r (2*r)),
    intervalIntegral.integral_comp_sub_left Q,intervalIntegral.integral_comp_add_left Q,
    ←intervalIntegral.integral_add_adjacent_intervals (y (x-2*r) x) (y x (x+2*r))]
  exact add_le_add (intervalIntegral.integral_mono_interval le_rfl (by linarith)
    (by linarith) (ae_restrict_of_ae w) (y _ _)) (intervalIntegral.integral_mono_interval (by linarith)
      (by linarith) le_rfl (ae_restrict_of_ae w) (y _ _))

end Fiber
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.slide_avg
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.box_swap
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.reverse
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.windows
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.front_sum
