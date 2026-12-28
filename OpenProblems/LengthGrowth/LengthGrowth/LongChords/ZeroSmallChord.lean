import LengthGrowth.LongChords.ZeroRetention

/-! # Short chord limits -/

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

theorem one_side (p : HasDerivAt f a x) (t m) :
    Tendsto (fun h => (f (x+h*t)-f x)/(m*h)) (𝓝[>] 0) (𝓝 (t*(a/m))) := by
  have j : HasDerivAt (fun h => x+h*t) t 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const t).const_add x
  have v : HasDerivAt (fun h => f (x+h*t)) (a*t) 0 :=
    (show HasDerivAt f a (x+0*t) by simpa using p).comp 0 j
  have h := (v.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).div_const m
  rw [show a*t/m=t*(a/m) by ring] at h
  apply h.congr'
  exact Eventually.of_forall fun y => by simp only [zero_add,zero_mul,add_zero,smul_eq_mul]; ring

theorem chord_small (p : HasDerivAt f a x) (m) :
    Tendsto (fun h => rate m h f x) (𝓝[>] 0) (𝓝 (a/m)) := by
  simpa only [rate,mul_one,one_mul] using one_side p 1 m

theorem across (p : HasDerivAt f a x) (m t) :
    Tendsto (fun h => rate m h f (x-h*t)) (𝓝[>] 0) (𝓝 (a/m)) := by
  have u := (one_side p (1-t) m).sub (one_side p (-t) m)
  rw [show (1-t)*(a/m)- -t*(a/m)=a/m by ring] at u
  apply u.congr'
  apply Eventually.of_forall
  intro h
  change _ - _ = rate m h f (x-h*t)
  rw [rate,show x-h*t+h=x+h*(1-t) by ring,show x+h*(-t)=x-h*t by ring]
  ring

theorem costs_small (l : 0<k) (p : HasDerivAt f a x) (q : HasDerivAt g b x)
    (n : 0≤t) (m d) :
    Tendsto (fun h => splitCost k (side d m f g x (h*t)/h)) (𝓝[>] 0)
      (𝓝 (splitCost k (t*size d (a/m) (b/m)))) ∧
    Tendsto (fun h => splitCost k (back d m f g x (h*t)/h)) (𝓝[>] 0)
      (𝓝 (splitCost k (t*size d (a/m) (b/m)))) := by
  have w {A B : ℝ → ℝ} (r : Tendsto A (𝓝[>] 0) (𝓝 (t*(a/m))))
      (s : Tendsto B (𝓝[>] 0) (𝓝 (t*(b/m)))) :
      Tendsto (fun h => splitCost k (size (t*d) (A h) (B h))) (𝓝[>] 0)
        (𝓝 (splitCost k (t*size d (a/m) (b/m)))) := by
    rw [←scale_size n]
    exact ((cost_continuous l.le).tendsto _).comp
      ((((r.pow 2).add (s.pow 2)).add_const ((t*d)^2)).sqrt)
  constructor
  · apply (w (one_side p t m) (one_side q t m)).congr'
    filter_upwards [self_mem_nhdsWithin] with h (i : 0<h)
    rw [side,shrink i,show d*(h*t)/h=t*d by field_simp]
    congr 2 <;> ring
  have u := (one_side p (-t) m).neg
  have v := (one_side q (-t) m).neg
  rw [neg_mul,neg_neg] at u v
  apply (w u v).congr'
  filter_upwards [self_mem_nhdsWithin] with h (i : 0<h)
  rw [back,shrink i,show d*(h*t)/h=t*d by field_simp]
  simp only [show x+h*(-t)=x-h*t by ring]
  congr 2 <;> ring
end Cap

end

/-! ## Limit of the averaged crossing defect -/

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

theorem box_limit (k : ℝ)
    (p : ∀ h,Measurable (F h))
    (j : ∀ h,0<h → ∀ t,0≤F h t ∧ F h t≤2/k)
    (r : ∀ t,0≤t → Tendsto (fun h => F h (h*t)) (𝓝[>] 0) (𝓝 (f t))) :
    Tendsto (fun h => box h (F h)) (𝓝[>] 0) (𝓝 (total f)) := by
  have v : Tendsto (fun h => ∫ t,F h (h*t) ∂sliceVol) (𝓝[>] 0)
      (𝓝 (∫ t,f t ∂sliceVol)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 2/k)
    · exact Eventually.of_forall fun h =>
        ((p h).comp (measurable_const.mul measurable_id')).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h (i : 0<h)
      exact Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs,abs_of_nonneg (j h i _).1]
        exact (j h i _).2
    · exact integrable_const _
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t u
    exact r t u.1.le
  simp only [total,intervalIntegral.integral_of_le zero_le_one]
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin] with h (i : 0<h)
  rw [box_total i,total,intervalIntegral.integral_of_le zero_le_one]

theorem weight_small (l : 0<k) (e : 0<d)
    (p : HasDerivAt f a x) (q : HasDerivAt g b x) (mf : Measurable f) (mg : Measurable g)
    (m : ℝ) :
    Tendsto (fun h => weight k d m f g h x) (𝓝[>] 0)
      (𝓝 (minus k d (a/m) (b/m))) := by
  have j (v : ℝ → ℝ) (j₁ : Measurable v) (j₂ : ∀ u,0≤v u)
      (r : ∀ t,0≤t → Tendsto (fun h => splitCost k (v (h*t)/h)) (𝓝[>] 0)
        (𝓝 (splitCost k (t*size d (a/m) (b/m))))) :
      Tendsto (levy k v) (𝓝[>] 0) (𝓝 (phi k d (a/m) (b/m))) := by
    unfold phi
    rw [←split_integral l.le (size_nn ..)]
    exact box_limit (F:=fun h t => splitCost k (v t/h)) k
      (fun h => (cost_continuous l.le).measurable.comp (j₁.div_const h))
      (fun _ i t => split_bounds l (div_nonneg (j₂ t) i.le)) r
  have o : Tendsto (fun h => over h (face k d m f g h) x) (𝓝[>] 0)
      (𝓝 (plus k d (a/m) (b/m))) := by
    have c := box_limit (F:=fun h t => face k d m f g h (x-t))
      (f:=fun _ => plus k d (a/m) (b/m)) k (fun h => by
        apply mplus l e <;> unfold rate <;> fun_prop)
      (fun _ _ _ => plus_range l _ _ _) (fun t _ => tplus l e (across p m t) (across q m t))
    simpa [total,over] using c
  rw [minus,two_mul]
  refine Tendsto.sub (Tendsto.add (j _ ?_ (fun _ => size_nn ..)
    (fun t i => (costs_small l p q i m d).1)) (j _ ?_ (fun _ => size_nn ..)
      (fun t i => (costs_small l p q i m d).2))) o
  · unfold side size
    fun_prop
  unfold back size
  fun_prop
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.costs_small
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.across
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.weight_small
