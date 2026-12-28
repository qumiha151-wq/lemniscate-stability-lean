import LengthGrowth.LongChords.ZeroPanel

/-! # Paired convergence by truncation -/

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

def inward (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem inward_pos (n) : 0 < inward n := by unfold inward; positivity
theorem inward_limit : Tendsto inward atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
  ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall inward_pos⟩

structure Tame (F W : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (B : ℝ) : Prop where
  main : Integrable g sliceVol
  meas : ∀ r,0<r → Measurable (F r)
  pos : ∀ r,0<r → ∀ x,0≤W r x
  control : ∀ r,0<r → Integrable (W r) sliceVol ∧ (∫ x,W r x ∂sliceVol)≤B
  cost : ∀ r,0<r → ∀ δ,0<δ → ∀ x, |F r x|≤δ*W r x+g x/δ

namespace Tame
variable (z₀ : Tame F W g B)
include z₀

theorem integrals (p : 0<r) :
    Integrable (F r) sliceVol ∧ (∫ x,|F r x| ∂sliceVol)≤B+∫ x,g x ∂sliceVol := by
  obtain ⟨u,j⟩ := z₀.control r p
  have b (x) : |F r x|≤W r x+g x := by
    simpa only [one_mul,div_one] using z₀.cost r p 1 zero_lt_one x
  have v := u.add z₀.main
  have w := v.mono' (z₀.meas r p).aestronglyMeasurable (Eventually.of_forall (by
    intro x;rw [Real.norm_eq_abs];exact b x))
  exact ⟨w,(integral_mono w.abs v b).trans (by simp only [Pi.add_apply,integral_add u z₀.main];gcongr)⟩

theorem limit_int (h : ∀ᵐ x ∂sliceVol,Tendsto (fun r => F r x) (𝓝[>] 0) (𝓝 (f x))) :
    Integrable f sliceVol := by
  have v := h.mono fun _ t => t.comp inward_limit
  have u := real_fatou (fun n => (z₀.integrals (inward_pos n)).1.abs)
    (fun _ => Eventually.of_forall fun _ => abs_nonneg _)
    (f:=fun x => |f x|) (v.mono fun _ w => w.abs)
    (fun n => (z₀.integrals (inward_pos n)).2)
  have j := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (z₀.meas _ (inward_pos n)).aestronglyMeasurable) v
  exact (integrable_norm_iff j).mp (by simpa only [Real.norm_eq_abs] using u.1)

theorem cap (p : 0<r) : |total (F r)|≤B+total g := by
  simp only [total,intervalIntegral.integral_of_le zero_le_one]
  exact abs_integral_le_integral_abs.trans (z₀.integrals p).2
end Tame
end Cap

end

/-! ## Convergence against the fixed spatial velocity -/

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

namespace Tame
variable (z₀ : Tame F W g B)
include z₀

def trimError (F W : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (δ r x : ℝ) :=
  max (|F r x-f x|-δ*W r x) 0

theorem control_error (p : 0<r) (i : 0<δ) (u : Integrable f sliceVol) :
    Integrable (trimError F W f δ r) sliceVol ∧
    ∀ x,‖trimError F W f δ r x‖≤|g x|/δ+|f x| := by
  have h : AEStronglyMeasurable (trimError F W f δ r) sliceVol := by
    have q := (((z₀.integrals p).1.sub u).abs.sub ((z₀.control r p).1.const_mul δ)).aestronglyMeasurable
    exact q.sup aestronglyMeasurable_const
  have v (x) : ‖trimError F W f δ r x‖≤|g x|/δ+|f x| := by
    rw [Real.norm_eq_abs,trimError,abs_of_nonneg (le_max_right ..)]
    apply max_le _ (by positivity)
    linarith only [abs_sub (F r x) (f x),z₀.cost r p δ i x,
      div_le_div_of_nonneg_right (le_abs_self (g x)) i.le]
  exact ⟨((z₀.main.abs.div_const δ).add u.abs).mono' h (Eventually.of_forall v),v⟩

theorem vanish (h : ∀ᵐ x ∂sliceVol,Tendsto (fun r => F r x) (𝓝[>] 0) (𝓝 (f x))) (i : 0<δ) :
    Tendsto (fun r => ∫ x,trimError F W f δ r x ∂sliceVol) (𝓝[>] 0) (𝓝 0) := by
  have a (r) (p : 0<r) := z₀.control_error p i (z₀.limit_int h)
  nth_rw 3 [←integral_zero ℝ ℝ (μ:=sliceVol)]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => |g x|/δ+|f x|)
  · filter_upwards [self_mem_nhdsWithin] with r p
    exact (a r p).1.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r p
    exact Eventually.of_forall (a r p).2
  · exact (z₀.main.abs.div_const _).add (z₀.limit_int h).abs
  filter_upwards [h] with x t
  apply squeeze_zero' (Eventually.of_forall (fun _ => le_max_right ..))
    (g:=fun r => |F r x-f x|)
  · filter_upwards [self_mem_nhdsWithin] with r p
    exact max_le (sub_le_self _ (mul_nonneg i.le (z₀.pos r p x))) (abs_nonneg _)
  simpa only [sub_self,abs_zero] using (t.sub_const (f x)).abs

theorem pass (h : ∀ᵐ x ∂sliceVol,Tendsto (fun r => F r x) (𝓝[>] 0) (𝓝 (f x))) :
    Tendsto (fun r => total (F r)) (𝓝[>] 0) (𝓝 (total f)) := by
  have b : 0≤B := (integral_nonneg (z₀.pos 1 zero_lt_one)).trans (z₀.control 1 zero_lt_one).2
  apply Metric.tendsto_nhds.mpr
  intro ε j
  let δ := ε/2/(B+1)
  have i : 0<δ := by unfold δ;positivity
  have d : δ*B≤ε/2 := (mul_le_mul_of_nonneg_left (show B≤B+1 by linarith) i.le).trans_eq
    (div_mul_cancel₀ _ (by positivity))
  filter_upwards [(z₀.vanish h i).eventually (gt_mem_nhds (half_pos j)),
    self_mem_nhdsWithin] with r t (p : 0<r)
  have u := z₀.limit_int h
  have y := (z₀.control_error p i u).1
  have w := (z₀.control r p).1.const_mul δ
  simp only [total,intervalIntegral.integral_of_le zero_le_one,Real.dist_eq]
  rw [←integral_sub (z₀.integrals p).1 u]
  apply lt_of_le_of_lt abs_integral_le_integral_abs
  apply lt_of_le_of_lt (integral_mono (((z₀.integrals p).1.sub u).abs) (y.add w) ?_)
  · simp only [Pi.add_apply,integral_add y w,integral_const_mul]
    linarith only [t,d,mul_le_mul_of_nonneg_left (z₀.control r p).2 i.le]
  exact fun x => sub_le_iff_le_add.mp (le_max_left ..)
end Tame
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Tame.limit_int
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Tame.pass
