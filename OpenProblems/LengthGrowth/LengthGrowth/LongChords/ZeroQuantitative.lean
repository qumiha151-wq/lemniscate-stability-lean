import LengthGrowth.LongChords.ZeroCoefficients

/-! # Quantitative capped phase inequality -/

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

open Fiber

open Oscillation Oscillation.Rotor

open Dissipation.Gradient (squareCost)

def dissAt (k : ℝ) (μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s : ℝ) :=
  dissDensity k (μ s) (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s)
def dropAt (k : ℝ) (τ μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s : ℝ) :=
  deriv τ s*total (dissAt k μ Y₁ Y₂ s)

theorem active_cost (l : 0<k) (v : Visit z₁ τ μ Y₁ Y₂ σ s D)
    (i : Integrable (work μ Y₁ Y₂ s) sliceVol) :
    Integrable (dissAt k μ Y₁ Y₂ s) sliceVol ∧
    dropAt k τ μ Y₁ Y₂ s=debt k 0 τ μ Y₁ Y₂ s-returned k 0 τ μ Y₁ Y₂ s := by
  have w := to_fiber v i
  let P := fieldX μ Y₁ Y₂ s
  let Q := fieldY μ Y₁ Y₂ s
  let C := fun x => chargeZero k 0 μ Y₁ Y₂ s x*square μ Y₁ Y₂ s x
  let f := recoiling k 0 P Q
  let g := recoiling k 0 Q P
  have p : Integrable C sliceVol := (unsmooth_item l v).1
  have a : Integrable f sliceVol := (recoil_limit l w).1
  have b : Integrable g sliceVol := (recoil_limit l w.flip).1
  have h : dissAt k μ Y₁ Y₂ s=ᵐ[sliceVol] fun x => C x+3*mean/μ s*(f x+g x) := by
    filter_upwards [w.smooth_ae zero_le_one] with x j
    obtain ⟨t,u⟩ := charge_eq v.regular j.2.2
    dsimp only [C,chargeZero]
    rw [t,u]
    exact (gap_formula l j.2.2 j.1 j.2.1 _).symm
  have y : Integrable (fun x => f x+g x) sliceVol := a.add b
  refine ⟨(p.add (y.const_mul _)).congr h.symm,?_⟩
  have r : total (dissAt k μ Y₁ Y₂ s)=total C+3*mean/μ s*(total f+total g) := by
    simp only [total,intervalIntegral.integral_of_le zero_le_one]
    rw [integral_congr_ae h,integral_add p (y.const_mul _),integral_const_mul,integral_add a b]
  rw [dropAt,r]
  change _=total C*deriv τ s-(-3*mean*deriv τ s/μ s)*(total f+total g)
  ring

theorem drop_eq (l : 0<k) (v : Limit z₁ τ μ Y₁ Y₂) (j : SmallStress τ μ Y₁ Y₂) :
    dropAt k τ μ Y₁ Y₂=ᵐ[clockVol] debt k 0 τ μ Y₁ Y₂-returned k 0 τ μ Y₁ Y₂ := by
  filter_upwards [on_clock,v.clocks.speed_range,v.clocks.supported,j.1] with s y a b t
  rcases a.1.eq_or_lt with i|i
  · simp [dropAt,debt,returned,deposit,driver,←i]
  obtain ⟨_,_,_,r⟩ := v.active_visit y (b i)
  exact (active_cost l r (t i)).2

end Cap

end

/-! ## The quantitative capped inequality on every clock interval -/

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

open Fiber

open Oscillation Oscillation.Rotor

open Dissipation.Gradient (squareCost)

theorem quantitative (l : 0<k) (v : Limit z₁ τ μ Y₁ Y₂) (j : SmallStress τ μ Y₁ Y₂)
    (o : Strip t s) :
    Integrable (dropAt k τ μ Y₁ Y₂) clockVol ∧
    capped k μ Y₁ Y₂ s+(∫ x in t..s,dropAt k τ μ Y₁ Y₂ x)≤capped k μ Y₁ Y₂ t := by
  have p := (clock_loss l v o).1
  have q := (clock_return l v j o).1
  have y := drop_eq l v j
  refine ⟨(p.sub q).congr y.symm,?_⟩
  have z := unsmooth l v j o
  rw [←clock_read o,integral_congr_ae (ae_restrict_of_ae y)]
  simp only [Pi.sub_apply,integral_sub p.restrict q.restrict,clock_read o]
  linarith only [z]

theorem gap_nonneg (l : 0<k) (w a b : ℝ) : 0≤gapCost k w a b := by
  have j := (val_bounds l w).1
  unfold gapCost
  positivity

theorem diss_nonneg (l : 0<k) (p : 0<m) (P₁ P₂ x) : 0≤dissDensity k m P₁ P₂ x := by
  have u := cycle.mean_pos
  unfold dissDensity
  exact mul_nonneg (by unfold density;positivity) (gap_nonneg l _ _ _)

theorem drop_nonneg (l : 0<k) (v : Limit z₁ τ μ Y₁ Y₂) :
    ∀ᵐ x ∂clockVol,0≤dropAt k τ μ Y₁ Y₂ x := by
  filter_upwards [on_clock,v.clocks.speed_range] with x p j
  exact mul_nonneg j.1 (intervalIntegral.integral_nonneg zero_le_one
    fun _ _ => diss_nonneg l (v.pos p) _ _ _)

theorem capped_decreases (l : 0<k) (v : Limit z₁ τ μ Y₁ Y₂) (j : SmallStress τ μ Y₁ Y₂) :
    AntitoneOn (capped k μ Y₁ Y₂) unitSeg := by
  intro t a s b o
  have u : Strip t s := ⟨a.1,o,b.2⟩
  have h := (quantitative l v j u).2
  rw [←clock_read u] at h
  exact le_trans (le_add_of_nonneg_right (integral_nonneg_of_ae
    (ae_restrict_of_ae (drop_nonneg l v)))) h

end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.active_cost
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.drop_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.quantitative
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.capped_decreases
