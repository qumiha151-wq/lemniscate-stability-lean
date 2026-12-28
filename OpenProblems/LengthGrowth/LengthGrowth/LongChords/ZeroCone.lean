import LengthGrowth.LongChords.ZeroPeak

/-! # Cone control under inversion -/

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

structure Cone (P₁ P₂ : ℝ → ℝ) (a b A z : ℝ) : Prop where
  pos : 0<A
  nn : 0≤z
  narrow : 128*z≤A^2
  lo : ∀ x∈Icc a b,A^2/4≤Planar.rad P₁ P₂ x
  hi : ∀ x∈Icc a b,Planar.rad P₁ P₂ x≤A^2
  dx : ∀ x∈Icc a b,∀ y∈Icc a b,|P₁ x-P₁ y|≤z
  dy : ∀ x∈Icc a b,∀ y∈Icc a b,|P₂ x-P₂ y|≤z

theorem cone (o : b-a≤8*r) (i : ∀ x∈Icc a b,amplitude P₁ P₂ x≤A)
    (t : y∈Icc a b) (v : amplitude P₁ P₂ y=A) (j : 0<r)
    (n : 262144*r*localD P₁ P₂ a b<A^5) :
    ∃ z,Cone P₁ P₂ a b A z ∧ z^2=16*r*localD P₁ P₂ a b/A := by
  have q := w₀.wide o i t v j n
  have h₁ := local_nn P₁ P₂ (t.1.trans t.2)
  have h : 0<A := by
    have h₂ := (amp_nn ..).trans_eq v
    rcases h₂.eq_or_lt with r₀|r₀
    · rw [←r₀] at n
      exact False.elim (n.not_ge (by norm_num;positivity))
    exact r₀
  let z := √(16*r*localD P₁ P₂ a b/A)
  have z₁ : 0≤z := Real.sqrt_nonneg _
  have z₂ : z^2=16*r*localD P₁ P₂ a b/A := Real.sq_sqrt (by positivity)
  refine ⟨z,⟨h,z₁,?_,?_,?_,fun x s y u => Real.abs_le_sqrt (w₀.gap_sq o h q s u),?_⟩,z₂⟩
  · apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [mul_pow,z₂]
    apply le_of_mul_le_mul_right _ h
    rw [mul_assoc,div_mul_cancel₀ _ h.ne']
    linarith only [n]
  · intro x s
    rw [←amp_sq]
    linarith only [pow_le_pow_left₀ (half_pos h).le (q x s) 2]
  · intro x s
    rw [←amp_sq]
    exact pow_le_pow_left₀ (amp_nn ..) (i x s) _
  have q' : ∀ x∈Icc a b,A/2≤amplitude P₂ P₁ x := by rw [flipAmp];exact q
  intro x s y u
  have w := w₀.flip.gap_sq o h q' s u
  rw [localD,flipSmall] at w
  exact Real.abs_le_sqrt w

end Fiber
end Cap

end

/-! ## Inversion preserves a quantitative cone -/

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
theorem inv_gap (s : 0<N x y) (t : 0<N u v) :
    N (invX x y-invX u v) (invY x y-invY u v)*(N x y*N u v)=N (x-u) (y-v) := by
  unfold invX invY N at *
  field_simp
  ring

def width (A z : ℝ) := 32*z/A^4

omit w₀
namespace Cone
variable (c₀ : Cone P₁ P₂ a b A z)
include c₀

theorem reverse : Cone P₂ P₁ a b A z :=
  ⟨c₀.pos,c₀.nn,c₀.narrow,by rw [flipRad];exact c₀.lo,
    by rw [flipRad];exact c₀.hi,c₀.dy,c₀.dx⟩

theorem positive (s : x∈Icc a b) : 0<N (P₁ x) (P₂ x) := by
  have h := c₀.pos
  rw [←rad_sq]
  exact pow_pos (lt_of_lt_of_le (by positivity) (c₀.lo _ s)) _

theorem tight : width A z≤(1/A^2)/4 := by
  have h := c₀.pos
  rw [width]
  field_simp
  linarith only [c₀.narrow]

theorem inv_diff (s : x∈Icc a b) (t : y∈Icc a b) :
    |invX (P₁ x) (P₂ x)-invX (P₁ y) (P₂ y)|≤width A z := by
  have h := c₀.pos
  have j := c₀.nn
  let v := invX (P₁ x) (P₂ x)-invX (P₁ y) (P₂ y)
  let u := invY (P₁ x) (P₂ x)-invY (P₁ y) (P₂ y)
  have k : v^2*((A^2/4)^2*(A^2/4)^2)≤2*z^2 := by
    calc
      _ ≤ N v u*(Planar.rad P₁ P₂ x^2*Planar.rad P₁ P₂ y^2) := by
        refine mul_le_mul (le_add_of_nonneg_right (sq_nonneg _)) ?_ (by positivity) (Planar.pos ..)
        gcongr
        · exact c₀.lo _ s
        · exact c₀.lo _ t
      _ = N (P₁ x-P₁ y) (P₂ x-P₂ y) := by
        rw [rad_sq,rad_sq]
        exact inv_gap (c₀.positive s) (c₀.positive t)
      _ ≤ _ := by
        rw [N,two_mul]
        exact add_le_add (sq_le_sq.mpr ((c₀.dx _ s _ t).trans (le_abs_self _)))
          (sq_le_sq.mpr ((c₀.dy _ s _ t).trans (le_abs_self _)))
  apply le_of_sq_le_sq _ (show 0≤width A z by unfold width;positivity)
  rw [sq_abs,width,div_pow,le_div_iff₀ (by positivity)]
  change v^2 * _≤_
  linarith only [k,sq_nonneg z]

end Cone

end Fiber
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.cone
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.Cone.inv_diff
