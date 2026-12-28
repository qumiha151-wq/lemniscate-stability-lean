import LengthGrowth.LongChords.ZeroQuiet

/-! # Reducing the gradient difference to two anchored weights -/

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
def turn (k d m : ℝ) (f g : ℝ → ℝ) (z x : ℝ) :=
  grad k d ((f x-f z)/(m*(x-z))) ((g x-g z)/(m*(x-z)))

def piece (k d m : ℝ) (f g P₁ P₂ : ℝ → ℝ) (z x : ℝ) :=
  amplitude P₁ P₂ x^3*min (gapForce k d m f g |x-z| x^2) (4*turn k d m f g z x^2)

theorem piece_nn (k d m f g P₁ P₂ z x) : 0≤piece k d m f g P₁ P₂ z x :=
  mul_nonneg (pow_nonneg (amp_nn ..) _) (le_min (sq_nonneg _) (by positivity))

theorem min_gap (x y : ℝ) : (x-y)^2≤min ((x-y)^2) (4*x^2)+min ((x-y)^2) (4*y^2) := by
  rcases le_total ((x-y)^2) (4*x^2) with i|i
  · rw [min_eq_left i]
    exact le_add_of_nonneg_right (le_min (sq_nonneg _) (by positivity))
  rw [min_eq_right i]
  rcases le_total ((x-y)^2) (4*y^2) with j|j
  · rw [min_eq_left j]
    exact le_add_of_nonneg_left (by positivity)
  rw [min_eq_right j]
  linarith only [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]

theorem by_both (i : 0<h) (k d m f g P₁ P₂ x) :
    amplitude P₁ P₂ x^3*gapForce k d m f g h x^2≤
      piece k d m f g P₁ P₂ (x-h) x+piece k d m f g P₁ P₂ (x+h) x := by
  have j (f : ℝ → ℝ) : (f x-f (x-h))/(m*(x-(x-h)))=rate m h f (x-h) := by
    rw [rate,sub_add_cancel,sub_sub_cancel]
  have q (f : ℝ → ℝ) : (f x-f (x+h))/(m*(x-(x+h)))=rate m h f x := by
    rw [rate,show x-(x+h)= -h by ring,mul_neg,div_neg,←neg_div,neg_sub]
  rw [piece,piece,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (amp_nn ..) _)
  simp only [turn,j,q]
  simp only [sub_sub_cancel,show x-(x+h)= -h by ring,abs_neg,abs_of_pos i]
  exact min_gap (force k d m f g h (x-h)) (force k d m f g h x)

def uniformK (M k d : ℝ) := (√M)^3*(4*((1/k)/d)^2)
include w₀

theorem piece_cap (l : 0<k) (e : 0<d) (z x) :
    piece k d m f g P₁ P₂ z x≤uniformK M k d := by
  have j : amplitude P₁ P₂ x≤√M := Real.sqrt_le_sqrt (w₀.top x)
  unfold piece uniformK
  refine mul_le_mul (pow_le_pow_left₀ (amp_nn ..) j 3) ((min_le_right ..).trans ?_)
    (le_min (sq_nonneg _) (by positivity)) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr ((grad_cap l e _ _).trans (le_abs_self _))) (by norm_num)

end Fiber
end Cap

end

/-! ## Controlling the gradient by each return weight -/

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
def decayK (k d : ℝ) := 4*(1/k)^2*(1/d^2+4)
theorem decay_pos (k d) : 0≤decayK k d := by unfold decayK;positivity

theorem decay (l : 0<k) (e : 0<d) (v : |u|≤2*size d x y) :
    4*grad k d x y^2≤decayK k d/(1+u^2) := by
  have h := size_pos e x y
  have t := (le_abs_self _).trans (size_lo d x y)
  have j : 1+u^2≤size d x y^2*(1/d^2+4) := by
    rw [mul_add,←mul_div_assoc,mul_one]
    apply add_le_add
    · rw [le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_left₀ e.le t 2
    have p := pow_le_pow_left₀ (abs_nonneg _) v 2
    rw [sq_abs] at p
    linarith only [p]
  have a := sq_le_sq.mpr ((grad_est l h).trans (le_abs_self _))
  rw [div_pow] at a
  refine le_trans (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤4)) ?_
  rw [le_div_iff₀ (by positivity),decayK]
  apply le_trans (mul_le_mul_of_nonneg_left j (by positivity))
  apply le_of_eq
  field_simp

theorem arm_bound (i : 0<r) (j : |x-z|≤2*r) (t : x≠z) (m f) :
    |arm m r (f z) f x|≤2*|(f x-f z)/(m*(x-z))| := by
  rw [arm,show (f x-f z)/(m*r)=(f x-f z)/(m*(x-z))*((x-z)/r) by
    have y := sub_ne_zero.mpr t
    by_cases u : m=0
    · simp [u]
    field_simp]
  rw [abs_mul,mul_comm,abs_div (x-z),abs_of_pos i]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ i).mpr j) (abs_nonneg _)

theorem arm_decay (l : 0<k) (e : 0<d) (i : 0<r) (j : |x-z|≤2*r) (t : x≠z) (m f g) :
    4*turn k d m f g z x^2≤decayK k d/(1+arm m r (f z) f x^2) ∧
    4*turn k d m f g z x^2≤decayK k d/(1+arm m r (g z) g x^2) := by
  unfold turn
  refine ⟨decay l e ((arm_bound i j t m f).trans
    (mul_le_mul_of_nonneg_left (size_x ..) (by norm_num))),decay l e ?_⟩
  rw [swap]
  exact (arm_bound i j t m g).trans (mul_le_mul_of_nonneg_left (size_x ..) (by norm_num))

end Fiber
end Cap

end

/-! ## A local estimate with a fixed return point -/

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
theorem radial_share (P₁ P₂ x) :
    (P₁ x)^2/Planar.rad P₁ P₂ x+(P₂ x)^2/Planar.rad P₁ P₂ x=Planar.rad P₁ P₂ x := by
  rw [←add_div,←show Planar.rad P₁ P₂ x^2=P₁ x^2+P₂ x^2 from rad_sq ..]
  rcases (rad_nn P₁ P₂ x).eq_or_lt with i|i
  · simp [←i]
  rw [pow_two,mul_div_cancel_right₀ _ i.ne']

theorem share_load (l : 0<k) (e : 0<d) (i : 0<r) (j : |x-z|≤2*r)
    (v : amplitude P₁ P₂ x≤A) (m f g) :
    piece k d m f g P₁ P₂ z x ≤ decayK k d*
      (A*loadAt m r (f z) f P₁ P₂ x+A*loadAt m r (g z) g P₂ P₁ x) := by
  have a := (amp_nn ..).trans v
  by_cases h : x=z
  · have h₀ : gapForce k d m f g |x-z| x=0 := by simp [gapForce,h]
    have u := (load_range m r (f z) f P₁ P₂ x).1
    have t := (load_range m r (g z) g P₂ P₁ x).1
    exact le_trans (b:=0)
      (by simp only [piece,h₀,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
          exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (amp_nn ..) _) (min_le_left ..))
      (mul_nonneg (decay_pos ..) (by positivity))
  obtain ⟨r₁,r₂⟩ := arm_decay l e i j h m f g
  have p := rad_nn P₁ P₂ x
  have q : amplitude P₁ P₂ x^3≤A*Planar.rad P₁ P₂ x := by
    rw [←amp_sq,pow_succ];exact (mul_comm ..).trans_le (mul_le_mul_of_nonneg_right v (sq_nonneg _))
  unfold piece
  refine (mul_le_mul q (min_le_right ..) (le_min (sq_nonneg _) (by positivity))
    (mul_nonneg a p)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left r₁
    (show 0≤A*(P₁ x^2/Planar.rad P₁ P₂ x) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left r₂
    (show 0≤A*(P₂ x^2/Planar.rad P₁ P₂ x) by positivity)
  rw [loadAt,loadAt,flipRad P₂ P₁]
  conv_lhs => rw [←radial_share P₁ P₂ x]
  simp only [div_eq_mul_inv] at *
  linarith only [h₁,h₂]

end Fiber
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.by_both
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.piece_cap
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.arm_decay
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.share_load
