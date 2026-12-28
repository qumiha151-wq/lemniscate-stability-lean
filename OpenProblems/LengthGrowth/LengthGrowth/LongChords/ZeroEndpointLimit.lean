import LengthGrowth.LongChords.ZeroDebt

/-! # Dyadic averages and BV endpoints -/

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

theorem octave (i : 0<r) : Band r (2*r) := ⟨i,by linarith⟩

theorem short_intervals {P : ℝ → Prop} (u : ∀ᶠ h in 𝓝[>] 0,P h) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),∀ h∈Icc r (2*r),P h := by
  obtain ⟨b,j,t⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp u
  filter_upwards [Ioo_mem_nhdsGT (half_pos j)] with r p h y
  exact t ⟨p.1.trans_le y.1,y.2.trans_lt (by linarith [p.2])⟩

theorem log_two : 0<log 2 := Real.log_pos (by norm_num)

theorem octave_mass (i : 0<r) (B : ℝ) :
    logInt r (2*r) (fun _ => B) = B * log 2 := by
  have z : (0:ℝ)∉uIcc r (2*r) := by
    rw [uIcc_of_le (octave i).ord]
    exact fun t => i.not_ge t.1
  simp only [logInt,div_eq_mul_inv,intervalIntegral.integral_const_mul,integral_inv z,
    mul_inv_cancel_right₀ i.ne']

theorem octave_change (i : 0<r) (f : ℝ → ℝ) :
    logInt r (2*r) f = logInt 1 2 (fun x => f (r*x)) := by
  have t := intervalIntegral.integral_comp_mul_left (a:=1) (b:=2)
    (fun x => f x/x) i.ne'
  simp only [smul_eq_mul,mul_one,mul_comm r (2:ℝ)] at t
  unfold logInt
  rw [←mul_inv_cancel_left₀ i.ne' (∫ x in r..2*r,f x/x),←t,
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [div_eq_mul_inv,mul_inv]
  calc
    _ = r*r⁻¹*(f (r*x)*x⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ i.ne',one_mul]

theorem scale_down (i : 0<x) :
    Tendsto (fun r => r*x) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [zero_mul] using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const x
  filter_upwards [self_mem_nhdsWithin] with r j
  exact mul_pos j i
end Cap

end

/-! ## Endpoint phase from almost everywhere BV differentiation -/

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

theorem octave_limit (p : Measurable f) (u : Tendsto f (𝓝[>] 0) (𝓝 x)) :
    Tendsto (fun r => logInt r (2*r) f) (𝓝[>] 0) (𝓝 (x*log 2)) := by
  have j : Tendsto (fun r => logInt 1 2 (fun t => f (r*t))) (𝓝[>] 0)
      (𝓝 (logInt 1 2 (fun _ => x))) := by
    simp only [logInt,intervalIntegral.integral_of_le (show (1:ℝ)≤2 by norm_num)]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => |x|+1)
    · exact Eventually.of_forall fun _ =>
        ((p.comp (measurable_const.mul measurable_id')).div measurable_id').aestronglyMeasurable
    · filter_upwards [short_intervals (u.abs.eventually (gt_mem_nhds
        (show |x| < |x|+1 by linarith))),self_mem_nhdsWithin] with r a (i : 0<r)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t z
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (zero_lt_one.trans z.1)]
      exact (div_le_self (abs_nonneg _) z.1.le).trans (a (r*t) ⟨le_mul_of_one_le_right i.le z.1.le,
        mul_le_mul_of_nonneg_left z.2 i.le |>.trans_eq (mul_comm ..)⟩).le
    · exact integrableOn_const measure_Ioc_lt_top.ne
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t z
    exact (u.comp (scale_down (zero_lt_one.trans z.1))).div_const t
  rw [show logInt 1 2 (fun _ => x)=x*log 2 by
    simpa only [mul_one] using octave_mass zero_lt_one x] at j
  exact j.congr' (by filter_upwards [self_mem_nhdsWithin] with r i;exact (octave_change i f).symm)

def reading (k d m : ℝ) (f g : ℝ → ℝ) :=
  m*total (fun x => phi k d (deriv f x/m) (deriv g x/m))

def readAt (k d : ℝ) (μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s) :=
  reading k d (μ s) (canon Y₁ s) (canon Y₂ s)

theorem value_small (l : 0<k) (u : BV A B f) (v : BV A B g) (m d) :
    Tendsto (value k d m f g) (𝓝[>] 0) (𝓝 (reading k d m f g)) := by
  unfold value reading
  apply Tendsto.const_mul
  simp only [total,intervalIntegral.integral_of_le zero_le_one]
  have a := u.measurable
  have b := v.measurable
  have c : Measurable (fun z : ℝ × ℝ => phi k d z.1 z.2) :=
    (cphi l continuous_const continuous_fst continuous_snd).measurable
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1/k)
  · apply Eventually.of_forall
    intro h
    apply Measurable.aestronglyMeasurable
    unfold edge
    apply Measurable.comp (g:=fun z : ℝ × ℝ => phi k d z.1 z.2)
      (f:=fun x => (rate m h f x,rate m h g x)) c
    unfold rate
    fun_prop
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
      rw [edge,phi,Real.norm_eq_abs,abs_of_nonneg (val_bounds l _).1]
      exact (val_bounds l _).2
  · exact integrableOn_const measure_Ioc_lt_top.ne
  filter_upwards [ae_restrict_of_ae u.localBV.ae_differentiableAt,
    ae_restrict_of_ae v.localBV.ae_differentiableAt] with x i j
  exact ((cphi l continuous_const continuous_fst continuous_snd).tendsto _).comp
    ((chord_small i.hasDerivAt m).prodMk_nhds (chord_small j.hasDerivAt m))
end Cap

end

/-! ## All clock endpoints on shrinking scale intervals -/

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

theorem value_meas (l : 0<k) (u : Measurable f) (v : Measurable g) (m d) :
    Measurable (value k d m f g) := by
  have j {f : ℝ → ℝ} (p : Measurable f) :
      Measurable (fun z : ℝ × ℝ => rate m z.1 f z.2) :=
    ((p.comp (measurable_snd.add measurable_fst)).sub (p.comp measurable_snd)).div
      (measurable_const.mul measurable_fst)
  have t : Measurable (Function.uncurry (edge k d m f g)) :=
    (show Measurable (fun z : ℝ × ℝ => phi k d z.1 z.2) from
      (cphi l continuous_const continuous_fst continuous_snd).measurable).comp
        ((j u).prodMk (j v))
  unfold value
  simp only [total,intervalIntegral.integral_of_le zero_le_one]
  exact measurable_const.mul t.stronglyMeasurable.integral_prod_right.measurable

theorem ends (l : 0<k) (a : Limit z₁ τ μ Y₁ Y₂) (v : s∈unitSeg) (d) :
    Tendsto (fun r => logInt r (2*r) (limitScore k d μ Y₁ Y₂ s)) (𝓝[>] 0)
      (𝓝 (readAt k d μ Y₁ Y₂ s*log 2)) :=
  let u := a.fst.canon.bv _ v
  let w := a.snd.canon.bv _ v
  octave_limit (value_meas l u.measurable w.measurable _ _) (value_small l u w _ _)
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.octave_change
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.octave_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.value_small
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.ends
