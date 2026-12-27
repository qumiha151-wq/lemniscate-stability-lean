import LengthGrowth.LongChords.GradientIdentification

/-! # Uniform convergence under inversion on moving slices -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}
open Planar
variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {F₁ F₂ J₁ J₂ U₁ U₂ P Q : ℕ → ℝ → ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ}
variable {p : Flow T K M} {K₀ : ℝ}

def Flow.mass (p : Flow T K M) (s : ℝ) :=
  p.clockEnergy s + (scale K)^2*p.size (p.phys s)

theorem Flow.mass_close (p : Flow T K M) (i : s∈Icc 0 1) :
    dist (p.mass s) (p.clockEnergy s)≤(scale K)^2*M := by
  have a := p.zoom
  have b : p.size (p.phys s)≤M := (div_le_iff₀ a).mpr (p.length _ (p.within i))
  have k : 0≤p.size (p.phys s) := div_nonneg (p.shape.length_nonneg _) a.le
  rw [mass,Real.dist_eq,add_sub_cancel_left,abs_of_nonneg (mul_nonneg (sq_nonneg _) k)]
  exact mul_le_mul_of_nonneg_left b (sq_nonneg _)

theorem Clocks.masses (cl : Clocks ps τ m₁) (hi : Tendsto k₁ atTop atTop) :
    TendstoUniformlyOn (fun n => (ps n).mass) m₁ atTop (Icc 0 1) := by
  have a : Tendsto (fun n => Material.scale (k₁ n)) atTop (𝓝 0) := by
    simpa only [Material.scale,one_div,Pi.inv_def,Function.comp_def] using
      ((tendsto_pow_atTop (by decide : 2≠0)).comp hi).inv_tendsto_atTop
  have b : Tendsto (fun n => (Material.scale (k₁ n))^2*M) atTop (𝓝 0) := by
    simpa using (a.pow 2).mul_const M
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ z
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp cl.energy _ (half_pos z),
    b.eventually (gt_mem_nhds (half_pos z))] with n q l
  intro x i
  exact (dist_triangle_right _ _ ((ps n).clockEnergy x)).trans_lt
    ((add_lt_add (q x i) (((ps n).mass_close i).trans_lt l)).trans_eq (add_halves _))

end Material
end Recovery

end

/-! ## A compact-interval test for uniform recovery -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}
open Planar
variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {F₁ F₂ J₁ J₂ U₁ U₂ P Q : ℕ → ℝ → ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ}
variable {p : Flow T K M} {K₀ : ℝ}

theorem uniform_test {R : ℕ → ℝ → ℝ} {L : ℝ → ℝ} (l : ContinuousOn L (Icc 0 1))
    (v : ∀ s∈Icc 0 1,∀ t : ℕ → ℝ,(∀ n,t n∈Icc 0 1) → Tendsto t atTop (𝓝 s) →
      ∀ k : ℕ → ℕ,Tendsto k atTop atTop → Tendsto (fun n => R (k n) (t n)) atTop (𝓝 (L s))) :
    TendstoUniformlyOn R L atTop (Icc 0 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ p
  by_contra h
  simp only [eventually_atTop,not_exists,not_forall,not_lt] at h
  choose j a t i u using h
  obtain ⟨s,q,k,r,b⟩ := isCompact_Icc.tendsto_subseq i
  have e := v s q (t ∘ k) (fun n => i (k n)) b (j ∘ k)
    ((tendsto_atTop_mono a tendsto_id).comp r.tendsto_atTop)
  have z := ((l s q).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨b,Eventually.of_forall (fun n => i (k n))⟩)).dist e
  rw [dist_self] at z
  obtain ⟨n,o⟩ := (z.eventually (gt_mem_nhds p)).exists
  exact o.not_ge (u (k n))

variable {R₁ R₂ : ℕ → ℝ → ℝ}

theorem pass_product {x₁ x₂ : ℕ → ℝ → ℝ} {x y : ℝ → ℝ}
    (u : TendstoUniformlyOn x₁ x atTop (Icc 0 1))
    (v : TendstoUniformlyOn x₂ y atTop (Icc 0 1))
    (r : ContinuousOn x (Icc 0 1)) (l : ContinuousOn y (Icc 0 1))
    (i : s∈Icc 0 1) {j : ℕ → ℕ} (k : Tendsto j atTop atTop) {t : ℕ → ℝ}
    (p : ∀ n,t n∈Icc 0 1) (o : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun n => N (x₁ (j n) (t n)) (x₂ (j n) (t n))) atTop (𝓝 (N (x s) (y s))) := by
  have a := tendsto_nhdsWithin_iff.mpr ⟨o,Eventually.of_forall p⟩
  exact (((Sequence.reindex k u).tendsto_comp (r s i) a).pow 2).add
    (((Sequence.reindex k v).tendsto_comp (l s i) a).pow 2)

end Material
end Recovery

end

/-! ## Inversion of the limiting position gradient on a good slice -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}
open Planar
variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {F₁ F₂ J₁ J₂ U₁ U₂ P Q : ℕ → ℝ → ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ}
variable {p : Flow T K M} {K₀ : ℝ}

variable {Z₁ Z₂ : ℕ → ℝ → ℝ} {X₁ X₂ : ℝ → ℝ} {w : ℕ → ℝ}
  (u₀ : TendstoUniformlyOn Z₁ X₁ atTop (Icc 0 1))
  (v₀ : TendstoUniformlyOn Z₂ X₂ atTop (Icc 0 1))
  (r₀ : ContinuousOn X₁ (Icc 0 1)) (l₀ : ContinuousOn X₂ (Icc 0 1))
  (b₀ : 0<c) (a₀ : ∀ n,∀ x∈Icc 0 1,c≤N (Z₁ n x) (Z₂ n x))
include u₀ v₀ a₀

theorem gradient_minimum (i : x∈Icc 0 1) : c≤N (X₁ x) (X₂ x) :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds
    (((u₀.tendsto_at i).pow 2).add ((v₀.tendsto_at i).pow 2)) (fun n => a₀ n x i)

include r₀ l₀ b₀

theorem stress_limit (d : Tendsto w atTop (𝓝 m)) :
    TendstoUniformlyOn (fun n x => w n*invX (Z₁ n x) (Z₂ n x))
      (fun x => m*invX (X₁ x) (X₂ x)) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (fun n x => w n*invY (Z₁ n x) (Z₂ n x))
      (fun x => m*invY (X₁ x) (X₂ x)) atTop (Icc 0 1) := by
  have z : ∀ x∈Icc 0 1,N (X₁ x) (X₂ x)≠0 :=
    fun _ i => (b₀.trans_le (gradient_minimum u₀ v₀ a₀ i)).ne'
  have h : ContinuousOn (fun x => N (X₁ x) (X₂ x)) (Icc 0 1) :=
    (r₀.pow 2).add (l₀.pow 2)
  constructor
  · apply uniform_test (continuousOn_const.mul (r₀.div h z))
    intro s i t p o j k
    have e := (Sequence.reindex k u₀).tendsto_comp (r₀ s i)
      (tendsto_nhdsWithin_iff.mpr ⟨o,Eventually.of_forall p⟩)
    exact (d.comp k).mul (e.div (pass_product u₀ v₀ r₀ l₀ i k p o) (z s i))
  · apply uniform_test (continuousOn_const.mul (l₀.div h z))
    intro s i t p o j k
    have e := (Sequence.reindex k v₀).tendsto_comp (l₀ s i)
      (tendsto_nhdsWithin_iff.mpr ⟨o,Eventually.of_forall p⟩)
    exact (d.comp k).mul (e.div (pass_product u₀ v₀ r₀ l₀ i k p o) (z s i))

end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Flow.mass_close
#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.masses
#print axioms LengthGrowth.LongChords.Recovery.Material.uniform_test
#print axioms LengthGrowth.LongChords.Recovery.Material.pass_product
#print axioms LengthGrowth.LongChords.Recovery.Material.gradient_minimum
#print axioms LengthGrowth.LongChords.Recovery.Material.stress_limit
