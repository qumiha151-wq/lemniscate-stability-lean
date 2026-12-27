import LengthGrowth.LongChords.StressFields

/-! # Weighted recovery of both components in the spatial supremum norm -/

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

theorem Clocks.subsequence (cl : Clocks ps τ m₁) {j : ℕ → ℕ} (k : Tendsto j atTop atTop) :
    Clocks (k₁:=k₁ ∘ j) (fun n => ps (j n)) τ m₁ :=
  ⟨Sequence.reindex k cl.physical, Sequence.reindex k cl.energy⟩

theorem Converge.subsequence (v : Converge ps F₁ C Y₁) {j : ℕ → ℕ} (k : Tendsto j atTop atTop) :
    Converge (k₁:=k₁ ∘ j) (fun n => ps (j n)) (F₁ ∘ j) C Y₁ := by
  refine ⟨v.1,Metric.tendstoUniformlyOn_iff.mpr ?_,v.2.2⟩
  exact fun _ e => k.eventually (Metric.tendstoUniformlyOn_iff.mp v.2.1 _ e)

theorem raw_cap (w : Frenet.Axis c K₀ ε m) (x : ℝ) : |w.raw x|≤2*K₀ := by
  have i := zero_lt_one.trans_le w.large
  have a := mul_le_mul (w.ebd x) (w.boundT x) (abs_nonneg _) i.le
  have b := mul_le_mul (w.boundP x) (w.boundN x) (abs_nonneg _) i.le
  unfold Frenet.Axis.raw
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [a,b]

theorem Matched.raw_cap {J H P Q : ℝ → ℝ → ℝ} (a : Matched p c K₀ J H P Q)
    (l : s∈Icc 0 1) (x) : |curve p P s x|≤2*K₀ ∧ |curve p Q s x|≤2*K₀ := by
  obtain ⟨w,z,_,_,_,e,g⟩ := a s l
  simp only [curve,e,g]
  exact ⟨Material.raw_cap w x,Material.raw_cap z x⟩

def values (ps : ∀ n,Flow T (k₁ n) M) (P : ℕ → ℝ → ℝ → ℝ) (n : ℕ) :=
  curve (ps n) (P n)

def recoveredX (m : ℝ → ℝ) (Y Z : ℝ → ℝ → ℝ) (t x : ℝ) :=
  m t*invX (grad Y t x) (grad Z t x)
def recoveredY (m : ℝ → ℝ) (Y Z : ℝ → ℝ → ℝ) (t x : ℝ) :=
  m t*invY (grad Y t x) (grad Z t x)

end Material
end Recovery

end

/-! ## The two fields determined by the limiting position gradient -/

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

variable {r₁ : ℕ → ℝ} (hi : Tendsto k₁ atTop atTop)
  (co₁ : ∀ n,Coordinate (ps n) c K₀ (F₁ n) (U₁ n) (J₁ n))
  (co₂ : ∀ n,Coordinate (ps n) c K₀ (F₂ n) (U₂ n) (J₂ n))
  (enough : Frenet.price c K₀≤C)
  (conv₁ : Converge ps F₁ C Y₁) (conv₂ : Converge ps F₂ C Y₂)

  (cl : Clocks ps τ m₁) (a₁ : ∀ n,Matched (ps n) c K₀ (J₁ n) (J₂ n) (P n) (Q n))
include hi co₁ co₂ enough conv₁ conv₂ cl a₁

theorem restricted_stress (i : s∈Icc 0 1) {j : ℕ → ℕ} (k : Tendsto j atTop atTop)
    (l : ∀ n,(ps (j n)).loss ((ps (j n)).phys s)≤D) :
    (∀ x∈Icc 0 1,Frenet.floorSq K₀≤N (grad Y₁ s x) (grad Y₂ s x)) ∧
    TendstoUniformlyOn (fun n => values ps P (j n) s)
      (recoveredX m₁ Y₁ Y₂ s) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (fun n => values ps Q (j n) s)
      (recoveredY m₁ Y₁ Y₂ s) atTop (Icc 0 1) :=
  stress_at_moving_times (ps:=fun n => ps (j n)) (F₁:=F₁ ∘ j) (F₂:=F₂ ∘ j)
    (U₁:=U₁ ∘ j) (U₂:=U₂ ∘ j) (J₁:=J₁ ∘ j) (J₂:=J₂ ∘ j)
    (P:=P ∘ j) (Q:=Q ∘ j) (r₁:=fun _ => s) (hi.comp k)
    (fun n => co₁ (j n)) (fun n => co₂ (j n)) enough
    (fun _ => i) l (conv₁.subsequence k) (conv₂.subsequence k)
    i tendsto_const_nhds (cl.subsequence k) (fun n => a₁ (j n))

theorem paired_fields
    (cp : ∀ n,ContinuousOn (Function.uncurry (values ps P n)) (Icc 0 1 ×ˢ Icc 0 1))
    (cq : ∀ n,ContinuousOn (Function.uncurry (values ps Q n)) (Icc 0 1 ×ˢ Icc 0 1)) :
    Spatial ps (values ps P) (recoveredX m₁ Y₁ Y₂) (2*K₀) ∧
    Spatial ps (values ps Q) (recoveredY m₁ Y₁ Y₂) (2*K₀) := by
  refine ⟨⟨cp,fun n _ i x _ => ((a₁ n).raw_cap i x).1,?_⟩,
    ⟨cq,fun n _ i x _ => ((a₁ n).raw_cap i x).2,?_⟩⟩
  · intro s i j k D r
    exact (restricted_stress hi co₁ co₂ enough conv₁ conv₂ cl a₁ i k r).2.1
  · intro s i j k D r
    exact (restricted_stress hi co₁ co₂ enough conv₁ conv₂ cl a₁ i k r).2.2

end Material
end Recovery

end

/-! ## Squared supremum of the Euclidean stress error on a full period -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

open Weighted Planar
variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {H₁ : ℕ → ℝ → ℝ → ℝ} {R₁ : ℝ → ℝ → ℝ}

variable (a₀ : Spatial ps H₁ R₁ C)
include a₀

variable {H₂ : ℕ → ℝ → ℝ → ℝ} {R₂ : ℝ → ℝ → ℝ}

def gap₂ (f g p q : Field) := ‖(f-p)^2+(g-q)^2‖

omit a₀ in
theorem gap₂_value (f g p q : Field) :
    gap₂ f g p q=⨆ x : Icc (0:ℝ) 1, N (f x-p x) (g x-q x) := by
  rw [gap₂,ContinuousMap.norm_eq_iSup_norm]
  apply iSup_congr
  intro x
  simp only [ContinuousMap.add_apply,ContinuousMap.pow_apply,ContinuousMap.sub_apply,
    Real.norm_eq_abs,N]
  exact abs_of_nonneg (by positivity)

omit a₀ in
theorem gap₂_bound (f g p q : Field) :
    gap₂ f g p q≤dist f p^2+dist g q^2 := by
  rw [gap₂,dist_eq_norm,dist_eq_norm]
  exact (norm_add_le _ _).trans (add_le_add (norm_pow_le _ _) (norm_pow_le _ _))

variable (a₂ : Spatial ps H₂ R₂ C)
include a₂

theorem Spatial.paired :
    Tendsto (fun n => ∫ t,(ps n).alpha t*
      gap₂ (field (H₁ n t)) (field (H₂ n t)) (recovered ps R₁ t) (recovered ps R₂ t)
        ∂clockVol) atTop (𝓝 0) := by
  let u (n) (t) := gap₂ (finite H₁ n t) (finite H₂ n t) (recovered ps R₁ t) (recovered ps R₂ t)
  have p (n) (t) : 0≤weights ps n t*u n t :=
    mul_nonneg (a₀.observe.weight n t).1 (norm_nonneg _)
  have b (n) (t) : weights ps n t*u n t≤
      weights ps n t*dist (finite H₁ n t) (recovered ps R₁ t)^2+
      weights ps n t*dist (finite H₂ n t) (recovered ps R₂ t)^2 := by
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (gap₂_bound _ _ _ _) (a₀.observe.weight n t).1
  have l (t) : Tendsto (fun n => weights ps n t*u n t) atTop (𝓝 0) :=
    squeeze_zero (fun n => p n t) (fun n => b n t) (by
      simpa only [add_zero,recovered] using (a₀.observe.convergence t).add (a₂.observe.convergence t))
  have m (n) : AEStronglyMeasurable (fun t => weights ps n t*u n t) clockVol := by
    have g := ((field_ct (a₀.joint n)).stronglyMeasurable.sub a₀.strong).pow 2
    have h := ((field_ct (a₂.joint n)).stronglyMeasurable.sub a₂.strong).pow 2
    exact ((weights_ct ps n).stronglyMeasurable.mul (g.add h).norm).aestronglyMeasurable
  have c (n) (t) : ‖weights ps n t*u n t‖≤2*((T+M^2)*((2*C)^2+1)) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (p n t),two_mul]
    have i := mul_le_mul_of_nonneg_right (a₀.observe.weight n t).2
      (show 0≤(2*C)^2+1 by positivity)
    exact (b n t).trans (add_le_add ((a₀.observe.cost n t).trans i)
      ((a₂.observe.cost n t).trans i))
  have h := tendsto_integral_of_dominated_convergence (fun _ => 2*((T+M^2)*((2*C)^2+1)))
    m (integrable_const _) (fun n => Eventually.of_forall (c n)) (Eventually.of_forall l)
  rw [integral_zero] at h
  apply h.congr'
  filter_upwards with n
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x i
  simp only [weights,u,finite,trim_eq (Ioc_subset_Icc_self i)]

end Material
end Recovery

end

/-! ## The weighted strong recovery statement for actual paired stresses -/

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

variable {r₁ : ℕ → ℝ} (hi : Tendsto k₁ atTop atTop)
  (co₁ : ∀ n,Coordinate (ps n) c K₀ (F₁ n) (U₁ n) (J₁ n))
  (co₂ : ∀ n,Coordinate (ps n) c K₀ (F₂ n) (U₂ n) (J₂ n))
  (enough : Frenet.price c K₀≤C)
  (conv₁ : Converge ps F₁ C Y₁) (conv₂ : Converge ps F₂ C Y₂)

  (cl : Clocks ps τ m₁) (a₁ : ∀ n,Matched (ps n) c K₀ (J₁ n) (J₂ n) (P n) (Q n))
include hi co₁ co₂ enough conv₁ conv₂ cl a₁

variable (cp : ∀ n,ContinuousOn (Function.uncurry (values ps P n)) (Icc 0 1 ×ˢ Icc 0 1))
  (cq : ∀ n,ContinuousOn (Function.uncurry (values ps Q n)) (Icc 0 1 ×ˢ Icc 0 1))
include cp cq

theorem weighted_stress :
    ∃ X Y : ℝ → Field, StronglyMeasurable X ∧ StronglyMeasurable Y ∧
      (∀ᵐ s ∂clockVol,0<deriv τ s →
        ∀ x : Icc (0:ℝ) 1,
          Frenet.floorSq K₀≤N (grad Y₁ s x) (grad Y₂ s x) ∧
          X s x=recoveredX m₁ Y₁ Y₂ s x ∧ Y s x=recoveredY m₁ Y₁ Y₂ s x) ∧
      Tendsto (fun n => ∫ t,(ps n).alpha t*
        gap₂ (field (values ps P n t)) (field (values ps Q n t)) (X t) (Y t)
          ∂clockVol) atTop (𝓝 0) := by
  obtain ⟨a,b⟩ := paired_fields hi co₁ co₂ enough conv₁ conv₂ cl a₁ cp cq
  refine ⟨_,_,a.strong,b.strong,?_,a.paired b⟩
  filter_upwards [cl.supported,ae_restrict_mem measurableSet_Ioc] with s q l
  intro h x
  have i := Ioc_subset_Icc_self l
  have e : 0<Weighted.topSpeed (weights ps) s := q h
  choose k o w using a.observe.cross e
  have r := restricted_stress hi co₁ co₂ enough conv₁ conv₂ cl a₁ i
    (tendsto_atTop_mono o tendsto_id) (D:=(T+M^2)/(Weighted.topSpeed (weights ps) s/2))
    (fun n => (ps (k n)).loss_bound (half_pos e) (by
      have f := (w n).le; rwa [weights,trim_eq i] at f))
  exact ⟨r.1 _ x.2,a.equals i (q h) x,b.equals i (q h) x⟩

end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Matched.raw_cap
#print axioms LengthGrowth.LongChords.Recovery.Material.restricted_stress
#print axioms LengthGrowth.LongChords.Recovery.Material.paired_fields
#print axioms LengthGrowth.LongChords.Recovery.Material.gap₂_value
#print axioms LengthGrowth.LongChords.Recovery.Material.Spatial.paired
#print axioms LengthGrowth.LongChords.Recovery.Material.weighted_stress
