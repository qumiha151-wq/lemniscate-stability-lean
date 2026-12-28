import LengthGrowth.LongChords.ZeroStrict

/-! # The original phase at every clock time -/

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

theorem area_int (u : BV A B f) (v : BV A B g) :
    Integrable (Planar.rad (deriv f) (deriv g)) sliceVol := by
  have j {f} (p : BV A B f) : Integrable (deriv f) sliceVol := by
    have i : BoundedVariationOn f (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact ne_of_lt (p.variation.trans_lt ENNReal.ofReal_lt_top)
    exact i.intervalIntegrable_deriv.1
  have p := j u
  have q := j v
  have h : Measurable (Planar.rad (deriv f) (deriv g)) :=
    (((measurable_deriv f).pow_const 2).add ((measurable_deriv g).pow_const 2)).sqrt
  apply (p.abs.add q.abs).mono' h.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (rad_nn ..)]
  apply Real.sqrt_le_iff.mpr
  simp only [Pi.add_apply]
  exact ⟨by positivity,by nlinarith [sq_abs (deriv f x),sq_abs (deriv g x), mul_nonneg (abs_nonneg (deriv f x)) (abs_nonneg (deriv g x))]⟩

theorem sqrt_int (h : Integrable f sliceVol) :
    Integrable (fun x => √(f x)) sliceVol := by
  apply ((integrable_const (μ:=sliceVol) (1:ℝ)).add h.abs).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable h.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_iff.mpr
  simp only [Pi.add_apply]
  exact ⟨by positivity,by nlinarith [abs_nonneg (f x),le_abs_self (f x)]⟩

end Cap

end

/-! ## The endpoint phase is finite and satisfies the area bound -/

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

theorem sqrt_mean (h : Integrable f sliceVol) (p : ∀ x,0≤f x) :
    total (fun x => √(f x))≤√(total f) := by
  let a := total (fun x => √(f x))
  have t := (sqrt_int h).const_mul (2*a)
  have j : Integrable (fun x => 2*a*√(f x)-a^2) sliceVol := t.sub (integrable_const _)
  have w (x) : 2*a*√(f x)-a^2≤f x := by
    nlinarith only [sq_nonneg (√(f x)-a),Real.sq_sqrt (p x)]
  have l := integral_mono j h w
  rw [integral_sub t (integrable_const _),integral_const_mul] at l
  have y : (∫ _ : ℝ,a^2 ∂sliceVol)=a^2 := by
    simpa only [total,intervalIntegral.integral_of_le zero_le_one] using total_const (a^2)
  rw [y] at l
  have r : 2*a*a-a^2≤total f := by
    simpa only [a,total,intervalIntegral.integral_of_le zero_le_one] using l
  exact Real.le_sqrt_of_sq_le (by change a^2≤_;linarith only [r])

theorem phase_bound (w : 0<m) (u : BV A B f) (v : BV A B g) :
    phaseValue m f g≤√(m*total (Planar.rad (deriv f) (deriv g))) := by
  rw [←total_scale]
  exact sqrt_mean ((area_int u v).const_mul m) (fun _ => mul_nonneg w.le (rad_nn ..))

theorem cap_value (w : 0<m) (j : 0≤u) :
    m*√(u/m)=√(m*u) := by
  rw [Real.sqrt_div j,Real.sqrt_mul w.le]
  have t := Real.sqrt_pos.mpr w
  field_simp
  rw [Real.sq_sqrt w.le,mul_comm]

end Cap

end

/-! ## The uncapped phase at all clock times -/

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

theorem remove_cap (w : 0<μ s) (u : BV A B (canon Y₁ s)) (v : BV A B (canon Y₂ s)) :
    Tendsto (fun k => capped k μ Y₁ Y₂ s) (𝓝[>] 0) (𝓝 (phaseAt μ Y₁ Y₂ s)) := by
  let R := Planar.rad (deriv (canon Y₁ s)) (deriv (canon Y₂ s))
  let J := fun k x => μ s*PhaseLimit.cap k (R x/μ s)
  have p : Measurable R :=
    (((measurable_deriv _).pow_const 2).add ((measurable_deriv _).pow_const 2)).sqrt
  have t := sqrt_int ((area_int u v).const_mul (μ s))
  have j : Tendsto (fun k => total (J k)) (𝓝[>] 0) (𝓝 (phaseAt μ Y₁ Y₂ s)) := by
    apply (total_dominated (F:=J) (f:=fun x => √(μ s*R x)) t ?_ ?_ ?_).2
    · exact fun k i =>
        (measurable_const.mul ((cap_continuous i.le).measurable.comp (p.div_const (μ s)))).aestronglyMeasurable
    · intro k i
      apply Eventually.of_forall
      intro x
      have r : 0≤R x := rad_nn ..
      unfold J
      rw [Real.norm_eq_abs,PhaseLimit.cap,abs_of_nonneg (by positivity),←cap_value w r]
      exact mul_le_mul_of_nonneg_left (div_le_self (Real.sqrt_nonneg _)
        (le_add_of_nonneg_right (by positivity))) w.le
    apply Eventually.of_forall
    intro x
    have r : 0≤R x := rad_nn ..
    have h : ContinuousAt (fun k => J k x) 0 := by
      unfold J PhaseLimit.cap
      fun_prop (disch:=norm_num)
    simpa only [J,PhaseLimit.cap,zero_mul,add_zero,div_one,cap_value w r]
      using! h.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
  apply j.congr'
  exact Eventually.of_forall fun _ => total_scale ..

theorem phase_all_times (v : Limit z₁ τ μ Y₁ Y₂) (j : SmallStress τ μ Y₁ Y₂) :
    AntitoneOn (phaseAt μ Y₁ Y₂) unitSeg := by
  intro t h s i o
  apply le_of_tendsto_of_tendsto
    (remove_cap (v.pos i) (v.fst.canon.bv _ i) (v.snd.canon.bv _ i))
    (remove_cap (v.pos h) (v.fst.canon.bv _ h) (v.snd.canon.bv _ h))
  filter_upwards [self_mem_nhdsWithin] with k l
  exact capped_decreases l v j h i o

end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.area_int
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.sqrt_int
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.phase_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.phase_all_times
