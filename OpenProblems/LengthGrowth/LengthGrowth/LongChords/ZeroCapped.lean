import LengthGrowth.LongChords.ZeroUnsmoothing

/-! # Unsmoothing the loss and the two endpoints -/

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

theorem phi_zero (l : 0<k) (x y : ℝ) :
    Tendsto (fun d => phi k d x y) (𝓝 0) (𝓝 (phi k 0 x y)) :=
  (cphi (E:=ℝ) (a:=fun d => d) (f:=fun _ => x) (g:=fun _ => y)
    l continuous_id' continuous_const continuous_const).tendsto 0

theorem minus_zero (l : 0<k) (p : 0<size 0 x y) :
    Tendsto (fun d => minus k d x y) (𝓝[>] 0) (𝓝 (minus k 0 x y)) := by
  have i := phi_zero l x y
  have j := grad_zero l p
  have q := grad_zero l (x:=y) (y:=x) (by rw [swap];exact p)
  exact ((i.const_mul 2).sub (i.add ((j.mul_const x).add
    (q.mul_const y)))).mono_left nhdsWithin_le_nhds

theorem charge_eq (w : Regular m f g P₁ P₂) (v : 0<N (P₁ x) (P₂ x)) :
    deriv f x/m=polar P₁ P₂ x ∧ deriv g x/m=polar P₂ P₁ x := by
  rw [(w.dx _ v).deriv,(w.dy _ v).deriv,mul_div_cancel_left₀ _ w.mass.ne',
    mul_div_cancel_left₀ _ w.mass.ne',polar,polar,invX,invX,invY,flipN (P₂ x)]
  exact ⟨rfl,rfl⟩

theorem charge_m (l : 0<k) (e : 0<d) (μ Y₁ Y₂ s) :
    Measurable (chargeZero k d μ Y₁ Y₂ s) := by
  have p := (measurable_deriv (canon Y₁ s)).div_const (μ s)
  have q := (measurable_deriv (canon Y₂ s)).div_const (μ s)
  have c := cphi (E:=ℝ × ℝ) (a:=fun _ => d) (f:=Prod.fst) (g:=Prod.snd)
    l continuous_const continuous_fst continuous_snd
  exact (measurable_const.mul (c.measurable.comp (p.prodMk q))).sub (mplus l e p q)

theorem charge_range (l : 0<k) (d x y) : |minus k d x y|≤1/k := by
  have u : 0≤phi k d x y := (val_bounds l _).1
  obtain ⟨j,v⟩ := minus_range l d x y
  rwa [abs_of_nonneg (le_trans (div_nonneg u (by norm_num)) j)]

theorem unsmooth_item (l : 0<k) (v : Visit z₁ τ μ Y₁ Y₂ σ s D) :
    Integrable (fun x => chargeZero k 0 μ Y₁ Y₂ s x*square μ Y₁ Y₂ s x) sliceVol ∧
    Tendsto (fun d => item μ Y₁ Y₂ (chargeZero k d μ Y₁ Y₂) s)
      (𝓝[>] 0) (𝓝 (item μ Y₁ Y₂ (chargeZero k 0 μ Y₁ Y₂) s)) := by
  unfold item
  apply total_dominated (v.basic.1.const_mul (1/k))
  · exact fun _ i => (charge_m l i _ _ _ _).aestronglyMeasurable.mul v.basic.1.aestronglyMeasurable
  · intro d _
    exact Eventually.of_forall fun x => by
      have t : 0≤square μ Y₁ Y₂ s x := cost_nn v.regular.mass _ _ _
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg t]
      exact mul_le_mul_of_nonneg_right (charge_range l _ _ _) t
  filter_upwards [v.regular.nz] with x j
  obtain ⟨p,q⟩ := charge_eq v.regular j
  simp only [chargeZero,p,q]
  exact (minus_zero l ((inv_pos.mpr (rad_pos j)).trans_le (smoothed_size j 0))).mul_const _

end Cap

end

/-! ## Uniform time bound and limit for the retained loss -/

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

theorem debt_clock (l : 0<k) (e : 0<d) (v : Limit z₁ τ μ Y₁ Y₂) :
    Integrable (debt k d τ μ Y₁ Y₂) clockVol ∧
      ∀ᵐ x ∂clockVol,‖debt k d τ μ Y₁ Y₂ x‖≤4/k*(T+M^2) := by
  have u := scaled_limit l e v
  refine ⟨(dominated (integrable_const (μ:=clockVol) (4/k*(T+M^2)))
    (F:=fun h x => atLoss k d τ μ Y₁ Y₂ x h) (fun h i => loss_meas l e i v)
    (fun h i => loss_dom l e i v) u).1,?_⟩
  filter_upwards [u,ae_all_iff.mpr (fun n => loss_dom l e (inward_pos n) v)] with x y t
  exact le_of_tendsto' (y.norm.comp inward_limit) t

theorem clock_loss (l : 0<k) (v : Limit z₁ τ μ Y₁ Y₂) (o : Strip t s) :
    Integrable (debt k 0 τ μ Y₁ Y₂) clockVol ∧
    Tendsto (fun d => ∫ x in t..s,debt k d τ μ Y₁ Y₂ x) (𝓝[>] 0)
      (𝓝 (∫ x in t..s,debt k 0 τ μ Y₁ Y₂ x)) := by
  apply clock_dominated o (integrable_const (4/k*(T+M^2))) (fun _ e => (debt_clock l e v).1)
    (fun _ e => (debt_clock l e v).2)
  filter_upwards [on_clock,v.clocks.supported,v.clocks.speed_range] with x a b y
  rcases y.1.eq_or_lt with i|i
  · simp only [debt,←i,mul_zero]
    exact tendsto_const_nhds
  obtain ⟨_,_,_,w⟩ := v.active_visit a (b i)
  exact (unsmooth_item l w).2.mul_const _

end Cap

end

/-! ## All-time capped phase after removing the smoothing parameter -/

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

theorem read_limit (l : 0<k) (μ Y₁ Y₂ s) :
    Tendsto (fun d => readAt k d μ Y₁ Y₂ s) (𝓝[>] 0)
      (𝓝 (readAt k 0 μ Y₁ Y₂ s)) := by
  let V := fun d x => phi k d (deriv (canon Y₁ s) x/μ s) (deriv (canon Y₂ s) x/μ s)
  have p := (measurable_deriv (canon Y₁ s)).div_const (μ s)
  have q := (measurable_deriv (canon Y₂ s)).div_const (μ s)
  have w (d) : Measurable (V d) := by
    have c := cphi (E:=ℝ × ℝ) (a:=fun _ => d) (f:=Prod.fst) (g:=Prod.snd)
      l continuous_const continuous_fst continuous_snd
    exact c.measurable.comp (p.prodMk q)
  have v (d x) : ‖V d x‖≤1/k := by
    unfold V phi
    rw [Real.norm_eq_abs,abs_of_nonneg (val_bounds l _).1]
    exact (val_bounds l _).2
  exact (total_dominated (integrable_const (1/k)) (F:=V) (f:=V 0)
    (fun d _ => (w d).aestronglyMeasurable) (fun d _ => Eventually.of_forall (v d))
    (Eventually.of_forall fun _ => (phi_zero l _ _).mono_left nhdsWithin_le_nhds)).2.const_mul _

def capped (k : ℝ) (μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s : ℝ) :=
  μ s*total (fun x => PhaseLimit.cap k
    (Planar.rad (deriv (canon Y₁ s)) (deriv (canon Y₂ s)) x/μ s))

theorem read_capped (w : 0<μ s) (k Y₁ Y₂) :
    readAt k 0 μ Y₁ Y₂ s=capped k μ Y₁ Y₂ s := by
  have h (x y : ℝ) : size 0 (x/μ s) (y/μ s)=√(N x y)/μ s := by
    rw [size,div_pow,div_pow,←add_div,zero_pow (by decide : 2≠0),add_zero,
      Real.sqrt_div (by positivity),Real.sqrt_sq w.le];rfl
  simp only [readAt,reading,phi,h,capped]
  rfl

theorem unsmooth (l : 0<k) (v : Limit z₁ τ μ Y₁ Y₂) (j : SmallStress τ μ Y₁ Y₂)
    (o : Strip t s) :
    capped k μ Y₁ Y₂ s+(∫ x in t..s,debt k 0 τ μ Y₁ Y₂ x)-
      (∫ x in t..s,returned k 0 τ μ Y₁ Y₂ x)≤capped k μ Y₁ Y₂ t := by
  rw [←read_capped (v.pos o.start),←read_capped (v.pos o.stop)]
  apply le_of_tendsto_of_tendsto
    (((read_limit l _ _ _ _).add (clock_loss l v o).2).sub (clock_return l v j o).2)
    (read_limit l _ _ _ _)
  filter_upwards [self_mem_nhdsWithin] with d e
  exact smoothed l e v j o

end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.unsmooth_item
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.clock_loss
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.unsmooth
