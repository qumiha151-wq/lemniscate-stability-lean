import LengthGrowth.LongChords.ZeroCone

/-! # Bounds for chords inside a cone -/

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

theorem close_rate (c₀ : Cone P₁ P₂ a b A z) (i : 0<h)
    (s : x∈Icc a b) (l : a≤y) (r : y+h≤b) :
    |rate m h f y-invX (P₁ x) (P₂ x)|≤width A z := by
  have w : Icc y (y+h) ⊆ Icc a b := Icc_subset_Icc l r
  have u (t) (j : t∈Icc y (y+h)) := w₀.dx t (c₀.positive (w j))
  obtain ⟨t,v,e⟩ := exists_hasDerivAt_eq_slope f (fun t => m*invX (P₁ t) (P₂ t))
    (show y<y+h by linarith)
    (fun t j => (u t j).continuousAt.continuousWithinAt)
    (fun t j => u t (Ioo_subset_Icc_self j))
  have g : rate m h f y=invX (P₁ t) (P₂ t) := by
    have p := w₀.mass
    rw [add_sub_cancel_left] at e
    rw [rate,mul_comm m,←div_div,←e]
    field_simp
  rw [g]
  exact c₀.inv_diff (w (Ioo_subset_Icc_self v)) s

omit w₀ in
theorem close_mix (i : |x-v|≤u) (j : |y-v|≤u) (l : t∈unitSeg) :
    |mix x y t-v|≤u := by
  have k : 0≤1-t := sub_nonneg.mpr l.2
  have p := mul_le_mul_of_nonneg_left i k
  have q := mul_le_mul_of_nonneg_left j l.1
  rw [show mix x y t-v=(1-t)*(x-v)+t*(y-v) by unfold mix;ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg k,abs_of_nonneg l.1]
  linarith only [p,q]

omit w₀ in
theorem inv_len (c₀ : Cone P₁ P₂ a b A z) (s : x∈Icc a b) :
    1/A^2≤|invX (P₁ x) (P₂ x)|+|invY (P₁ x) (P₂ x)| := by
  have u := c₀.positive s
  have h := rad_pos u
  have t : Planar.rad P₁ P₂ x≤|P₁ x|+|P₂ x| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith [sq_abs (P₁ x),sq_abs (P₂ x),mul_nonneg (abs_nonneg (P₁ x)) (abs_nonneg (P₂ x))]
  rw [invX,invY,abs_div,abs_div,abs_of_pos u,←add_div,←rad_sq]
  calc
    _ ≤ 1/Planar.rad P₁ P₂ x := one_div_le_one_div_of_le h (c₀.hi _ s)
    _ = Planar.rad P₁ P₂ x/Planar.rad P₁ P₂ x^2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right t (sq_nonneg _)

omit w₀ in
theorem size_lower (c₀ : Cone P₁ P₂ a b A z) (s : x∈Icc a b)
    (i : |u-invX (P₁ x) (P₂ x)|≤width A z) (j : |v-invY (P₁ x) (P₂ x)|≤width A z) (d) :
    1/A^2/4≤size d u v := by
  have w (a b t : ℝ) (i : |a-b|≤t) : |b|≤|a|+t := by
    linarith only [i,abs_sub_abs_le_abs_sub b a,abs_sub_comm a b]
  have t := size_x d v u
  rw [swap d v u] at t
  linarith only [t,size_x d u v,c₀.tight,w _ _ _ i,w _ _ _ j,inv_len c₀ s]

end Fiber
end Cap

end

/-! ## Hessian decay cancels the cost of inversion -/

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

def gapForce (k d m : ℝ) (f g : ℝ → ℝ) (h x : ℝ) :=
  force k d m f g h (x-h)-force k d m f g h x

theorem cone_gap (l : 0<k) (e : 0<d) (c₀ : Cone P₁ P₂ a b A z)
    (i : 0<h) (u : a≤x-h) (v : x+h≤b) :
    |gapForce k d m f g h x|≤6144/k*z := by
  have p : x∈Icc a b := ⟨by linarith,by linarith⟩
  have t := w₀.close_rate c₀ i p p.1 v
  have y := w₀.close_rate c₀ i p u (by linarith)
  have a₁ := w₀.flip.close_rate c₀.reverse i p p.1 v
  have b₁ := w₀.flip.close_rate c₀.reverse i p u (by linarith)
  have g₁ : invX (P₂ x) (P₁ x)=invY (P₁ x) (P₂ x) := by rw [invX,invY,flipN]
  rw [g₁] at a₁ b₁
  have h₁ := c₀.pos
  have r : 0<1/A^2/4 := by positivity
  have w {x y v : ℝ} (i : |x-v|≤width A z) (j : |y-v|≤width A z) :
      |x-y|≤2*width A z := (abs_sub_le x v y).trans (by rw [abs_sub_comm v];linarith)
  refine (grad_step l e r (x:=rate m h f x) (y:=rate m h g x)
    (a:=rate m h f (x-h)) (b:=rate m h g (x-h)) ?_).trans ?_
  · exact fun t₁ j => size_lower c₀ p (close_mix t y j) (close_mix a₁ b₁ j) d
  · apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (w y t) (w b₁ a₁))
      (show 0≤(3/k)/(1/A^2/4)^2 by positivity))
    unfold width
    apply le_of_eq
    field_simp
    ring

def goodK (M k : ℝ) := (6144/k)^2*16*M

theorem quiet (l : 0<k) (e : 0<d) (c₀ : Cone P₁ P₂ a b A z)
    (j : z^2=16*r*localD P₁ P₂ a b/A) (n : A^2≤M) (p : 0<r)
    (i : 0<h) (u : a≤x-h) (v : x+h≤b) :
    amplitude P₁ P₂ x^3*gapForce k d m f g h x^2≤goodK M k*r*localD P₁ P₂ a b := by
  have h₁ := c₀.pos
  have t := w₀.cone_gap l e c₀ i u v
  have b₁ := local_nn P₁ P₂ (show a≤b by linarith)
  have h₂ : amplitude P₁ P₂ x≤A := Real.sqrt_le_iff.mpr
    ⟨h₁.le,c₀.hi x ⟨by linarith,by linarith⟩⟩
  refine (mul_le_mul (pow_le_pow_left₀ (amp_nn ..) h₂ 3)
    (sq_le_sq.mpr (t.trans (le_abs_self _))) (sq_nonneg _) (by positivity)).trans ?_
  rw [mul_pow,j,goodK]
  calc
    _ = (6144/k)^2*16*A^2*r*localD P₁ P₂ a b := by field_simp
    _ ≤ _ := by gcongr

end Fiber
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.close_rate
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.size_lower
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.cone_gap
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.quiet
