import LengthGrowth.LongChords.ZeroTangent

/-! # Scale and time in the regular response -/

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

theorem test_meas (l : 0<k) (e : 0<d)
    (p : Measurable (Function.uncurry F)) (q : Measurable (Function.uncurry G))
    (v : Measurable μ) :
    Measurable (fun z : (ℝ × ℝ) × ℝ => testFn k d (μ z.1.1) z.1.2 (F z.1.1) (G z.1.1) z.2) := by
  have h : Measurable (fun z : (ℝ × ℝ) × ℝ => z.1.2) := measurable_fst.snd
  have s : Measurable (fun z : (ℝ × ℝ) × ℝ => z.1.1) := measurable_fst.fst
  have a {V : (ℝ × ℝ) × ℝ → ℝ} (j : Measurable V) :
      Measurable (fun z => force k d (μ z.1.1) (F z.1.1) (G z.1.1) z.1.2 (V z)) := by
    have b := (v.comp s).mul h
    exact m_grad l e (((p.comp (s.prodMk (j.add h))).sub (p.comp (s.prodMk j))).div b)
      (((q.comp (s.prodMk (j.add h))).sub (q.comp (s.prodMk j))).div b)
  exact ((a (measurable_snd.sub h)).sub (a measurable_snd)).div h

theorem work_meas (l : 0<k) (e : 0<d)
    (p : Measurable (Function.uncurry F)) (q : Measurable (Function.uncurry G))
    (v : Measurable μ) (u : Measurable (Function.uncurry U)) :
    Measurable (fun z : ℝ × ℝ =>
      pair (testFn k d (μ z.1) z.2 (F z.1) (G z.1)) (U z.1)) := by
  have h := (test_meas l e p q v).mul (u.comp (measurable_fst.fst.prodMk measurable_snd))
  simp only [pair,intervalIntegral.integral_of_le zero_le_one]
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem regular_meas (l : 0<k) (e : 0<d) (v : Limit z₁ τ μ Y₁ Y₂) :
    ∃ J : ℝ → ℝ → ℝ,Measurable (Function.uncurry J) ∧
      ∀ᵐ s ∂clockVol,regular k d τ μ Y₁ Y₂ s=J s := by
  obtain ⟨V,m₁,h₁⟩ := v.r_version (L:=first) (.inl ⟨rfl,rfl⟩)
  obtain ⟨Z,m₂,h₂⟩ := v.r_version (L:=Geometry.second) (.inr ⟨rfl,rfl⟩)
  let J (s h : ℝ) := if 0<deriv τ s then
    workAt k d (μ (trim s)) h (canon Y₁ (trim s)) (canon Y₂ (trim s)) (V s) (Z s) else 0
  have u := (v.mu_ct.comp_continuous trim_ct trim_mem).measurable
  have a := trace_meas v.fst (position_ct z₁ first)
  have b := trace_meas v.snd (position_ct z₁ Geometry.second)
  refine ⟨J,?_,?_⟩
  · have h : MeasurableSet {z : ℝ × ℝ | 0<deriv τ z.1} :=
      measurableSet_lt measurable_const ((measurable_deriv τ).comp measurable_fst)
    have r₁ := work_meas (F:=fun s => canon Y₁ (trim s)) (G:=fun s => canon Y₂ (trim s))
      (μ:=fun s => μ (trim s)) (U:=V) l e a b u m₁
    have r₂ := work_meas (F:=fun s => canon Y₂ (trim s)) (G:=fun s => canon Y₁ (trim s))
      (μ:=fun s => μ (trim s)) (U:=Z) l e b a u m₂
    have z := @Measurable.ite _ _ _ _ _ _ (fun z : ℝ × ℝ => 0<deriv τ z.1)
      (fun _ => inferInstance) h (r₁.add r₂)
      (measurable_const (a:=(0:ℝ)))
    exact z
  filter_upwards [h₁,h₂,on_clock,v.clocks.speed_range] with s a b u₀ r
  ext h
  rcases r.1.eq_or_lt with i|i
  · simp [regular,workAt,pair,J,regularR,←i]
  simp only [J,if_pos i,trim_eq u₀,regular,workAt]
  simp only [pair,intervalIntegral.integral_of_le zero_le_one]
  exact congrArg₂ (·+·)
    (integral_congr_ae ((a i).mono fun _ y => congrArg (_ * ·) y))
    (integral_congr_ae ((b i).mono fun _ y => congrArg (_ * ·) y))
end Cap

end

/-! ## A common bound in the two integration variables -/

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

def rateBound (k d r : ℝ) := (1/k/d+1/k/d)/r^2
def timeBound (T M c k d r : ℝ) := 2*rateBound k d r*(1+velocityBound T M c)

theorem per_coordinate (l : 0<k) (e : 0<d) (p : 0<r) (i : r≤h)
    (u : Integrable (fun x => V x^2) sliceVol) (b : total (fun x => V x^2)≤B) (m f g) :
    |pair (testFn k d m h f g) V/h|≤rateBound k d r*(1+B) := by
  have y : 0≤rateBound k d r := by unfold rateBound;positivity
  have j : Integrable (fun x => 1+V x^2) sliceVol := (integrable_const _).add u
  have t := j.const_mul (rateBound k d r)
  have c (x) : ‖testFn k d m h f g x*V x/h‖≤rateBound k d r*(1+V x^2) := by
    rw [Real.norm_eq_abs,mul_div_right_comm,abs_mul]
    exact mul_le_mul (sample_range l e p i m f g x) (by nlinarith [sq_nonneg (|V x|-1),sq_abs (V x)])
      (abs_nonneg _) y
  rw [pair,←intervalIntegral.integral_div,intervalIntegral.integral_of_le zero_le_one,
    ←Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le t (Eventually.of_forall c))
  rw [integral_const_mul,integral_add (integrable_const _) u]
  have z : (∫ _ : ℝ,(1:ℝ) ∂sliceVol)=1 := by
    simpa only [total,intervalIntegral.integral_of_le zero_le_one] using total_const 1
  rw [z]
  rw [total,intervalIntegral.integral_of_le zero_le_one] at b
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl b) y

theorem per_time (l : 0<k) (e : 0<d) (p : 0<r) (v : Limit z₁ τ μ Y₁ Y₂) :
    ∀ᵐ s ∂clockVol,∀ h∈Icc r (2*r),‖regular k d τ μ Y₁ Y₂ s h/h‖≤timeBound T M c k d r := by
  filter_upwards [v.r_slices (L:=first) (.inl ⟨rfl,rfl⟩),
    v.r_slices (L:=Geometry.second) (.inr ⟨rfl,rfl⟩)] with s a b h i
  rw [regular,workAt,add_div,Real.norm_eq_abs,timeBound,mul_assoc,two_mul]
  exact (abs_add_le ..).trans (add_le_add (per_coordinate l e p i.1 a.1 a.2 ..)
    (per_coordinate l e p i.1 b.1 b.2 ..))

end Cap

end

/-! ## Interchange of scales and arbitrary clock intervals -/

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

def workScale (k d : ℝ) (τ μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s r : ℝ) :=
  logInt r (2*r) (regular k d τ μ Y₁ Y₂ s)

theorem product_int (l : 0<k) (e : 0<d) (p : 0<r) (v : Limit z₁ τ μ Y₁ Y₂)
    {ρ : Measure ℝ} [IsFiniteMeasure ρ] (o : ρ≤clockVol) :
    Integrable (Function.uncurry fun s h => regular k d τ μ Y₁ Y₂ s h/h)
      (ρ.prod (volume.restrict (Ioc r (2*r)))) := by
  let ρ₁ := volume.restrict (Ioc r (2*r))
  obtain ⟨J,u,j⟩ := regular_meas l e v
  have x : ∀ᵐ z ∂ρ.prod ρ₁,regular k d τ μ Y₁ Y₂ z.1=J z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_mono o j)
  apply (integrable_const (timeBound T M c k d r)).mono'
  · apply (u.div measurable_snd).aestronglyMeasurable.congr
    filter_upwards [x] with z i
    change J z.1 z.2/z.2=regular k d τ μ Y₁ Y₂ z.1 z.2/z.2
    rw [i]
  have b : ∀ᵐ z ∂ρ.prod ρ₁,∀ h∈Icc r (2*r),‖regular k d τ μ Y₁ Y₂ z.1 h/h‖≤timeBound T M c k d r :=
    Measure.quasiMeasurePreserving_fst.ae (ae_mono o (per_time l e p v))
  have a : ∀ᵐ z ∂ρ.prod ρ₁,z.2∈Ioc r (2*r) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [a,b] with z i j
  exact j _ (Ioc_subset_Icc_self i)

theorem workScale_int (l : 0<k) (e : 0<d) (p : 0<r) (v : Limit z₁ τ μ Y₁ Y₂) :
    Integrable (fun s => workScale k d τ μ Y₁ Y₂ s r) clockVol := by
  simp only [workScale,logInt,intervalIntegral.integral_of_le (octave p).ord]
  exact (product_int l e p v le_rfl).integral_prod_left

theorem workScale_swap (l : 0<k) (e : 0<d) (p : 0<r) (v : Limit z₁ τ μ Y₁ Y₂) (o : Strip t s) :
    logInt r (2*r) (during t s (regular k d τ μ Y₁ Y₂))=
      during t s (workScale k d τ μ Y₁ Y₂) r := by
  have j := product_int l e p v (Measure.restrict_le_self (s:=Ioc t s))
  simp only [logInt,during,workScale,←clock_read o,
    intervalIntegral.integral_of_le (octave p).ord,←integral_div]
  exact (integral_integral_swap j).symm
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.regular_meas
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.per_time
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.workScale_swap
