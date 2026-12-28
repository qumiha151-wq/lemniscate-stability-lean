import LengthGrowth.LongChords.ZeroSquare

/-! # Transfer of lower bounds to the limiting physical clock -/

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
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average

variable {J : ℕ → ℝ → ℝ} {f g b₀ : ℝ → ℝ} {B : ℝ} {S : Set ℝ}

def LowerAt (ps : ∀ n,Flow T (k₁ n) M) (J : ℕ → ℝ → ℝ) (s a : ℝ) :=
  ∀ j : ℕ → ℕ,Tendsto j atTop atTop → ∀ D : ℝ,
    (∀ n,(ps (j n)).loss ((ps (j n)).phys s)≤D) →
    ∀ b : ℝ,b<a → ∀ᶠ n in atTop,b*(ps (j n)).alpha s≤J (j n) s

theorem LowerAt.mono (e : LowerAt ps J s a) (h : b≤a) : LowerAt ps J s b :=
  fun j k D y _ l => e j k D y _ (l.trans_le h)

theorem LowerAt.zero (h : ∀ n,0≤J n s) : LowerAt ps J s 0 :=
  fun j _ _ _ _ l => Eventually.of_forall fun n =>
    (mul_nonpos_of_nonpos_of_nonneg l.le ((ps (j n)).speed_bounds s).1).trans (h (j n))

theorem LowerAt.error (e : LowerAt ps J s a) (p : 0≤a) (h : ∀ n,0≤J n s) :
    Tendsto (fun n => max 0 (a*(ps n).alpha s-J n s)) atTop (𝓝 0) := by
  have z := (ps 0).duration
  apply Metric.tendsto_nhds.mpr
  intro ε i
  by_contra! u
  choose j t l using frequently_atTop.mp u
  have v := tendsto_atTop_mono t tendsto_id
  have w (n) : ε≤a*(ps (j n)).alpha s-J (j n) s := by
    have k := l n
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_max_left _ _)] at k
    exact (le_max_iff.mp k).resolve_left i.not_ge
  have r := div_pos i (show 0<a+1 by positivity)
  have y (n) : (ps (j n)).loss ((ps (j n)).phys s)≤(T+M^2)/(ε/(a+1)) := by
    apply (ps _).loss_bound r
    rw [div_le_iff₀ (by positivity)]
    linarith only [w n,h (j n),((ps (j n)).speed_bounds s).1]
  let δ := ε/(T+M^2+1)
  have d : 0<δ := by unfold δ;positivity
  have o : δ*(T+M^2+1)=ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨n,f⟩ := (e j v _ y (a-δ) (sub_lt_self _ d)).exists
  have g := mul_le_mul_of_nonneg_left ((ps (j n)).speed_bounds s).2 d.le
  linarith only [w n,f,o,g,d]

end

/-! ## Real-valued Fatou bounds for the two integrations -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average

variable {J : ℕ → ℝ → ℝ} {f g b₀ : ℝ → ℝ} {B : ℝ} {S : Set ℝ}

theorem real_fatou {ν : Measure ℝ} (i : ∀ n,Integrable (J n) ν)
    (p : ∀ n,∀ᵐ x ∂ν,0≤J n x) (h : ∀ᵐ x ∂ν,Tendsto (fun n => J n x) atTop (𝓝 (f x)))
    (b : ∀ n,(∫ x,J n x ∂ν)≤B) :
    Integrable f ν ∧ (∫ x,f x ∂ν)≤B := by
  have t := lintegral_liminf_le' (μ:=ν) (u:=atTop)
    (f:=fun n x => ENNReal.ofReal (J n x)) (fun n => (i n).aemeasurable.ennreal_ofReal)
  have v : ∀ᵐ x ∂ν,0≤f x := by
    filter_upwards [ae_all_iff.mpr p,h] with x d l
    exact ge_of_tendsto l (Eventually.of_forall d)
  have a : (∫⁻ x,ENNReal.ofReal (f x) ∂ν)≤ENNReal.ofReal B := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (t.trans ?_)
    · filter_upwards [h] with x g
      exact (ENNReal.tendsto_ofReal g).liminf_eq.symm
    · refine liminf_le_of_le (h:=?_)
      intro z y
      obtain ⟨n,k⟩ := y.exists
      rw [←ofReal_integral_eq_lintegral_ofReal (i n) (p n)] at k
      exact k.trans (ENNReal.ofReal_le_ofReal (b n))
  have r : Integrable f ν := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (i n).aestronglyMeasurable) h,?_⟩
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) (a.trans_lt ENNReal.ofReal_lt_top)
    filter_upwards [v] with x m
    rw [←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg m]
  rw [←ofReal_integral_eq_lintegral_ofReal r v] at a
  exact ⟨r,(ENNReal.ofReal_le_ofReal_iff ((integral_nonneg_of_ae (p 0)).trans (b 0))).mp a⟩

end

/-! ## Integrated error for a bounded target -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average

variable {J : ℕ → ℝ → ℝ} {f g b₀ : ℝ → ℝ} {B : ℝ} {S : Set ℝ}

structure LowerClock (ps : ∀ n,Flow T (k₁ n) M) (J : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  integrable : ∀ n,Integrable (J n) clockVol
  finite : ∀ᵐ s ∂clockVol,∀ n,0≤J n s
  meas : AEStronglyMeasurable f clockVol
  positive : ∀ᵐ s ∂clockVol,0≤f s
  lower : ∀ᵐ s ∂clockVol,LowerAt ps J s (f s)

theorem weight_bound (ps : ∀ n,Flow T (k₁ n) M) (n s) :
    weights ps n s ∈ Icc 0 (T+M^2) := (ps n).speed_bounds _

def deficit (ps : ∀ n,Flow T (k₁ n) M) (J : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (n s) :=
  max 0 (f s*weights ps n s-J n s)

namespace LowerClock
variable (d₁ : LowerClock ps J f) (cl : Clocks ps τ μ)
include d₁

theorem approx (a : Integrable f clockVol) (S : Set ℝ) :
    (∀ n,Integrable (deficit ps J f n) clockVol) ∧
    Tendsto (fun n => ∫ s in S,deficit ps J f n s ∂clockVol) atTop (𝓝 0) := by
  have m (n) : AEStronglyMeasurable (deficit ps J f n) clockVol :=
    aestronglyMeasurable_const.sup ((d₁.meas.mul (weights_ct ps n).aestronglyMeasurable).sub
      (d₁.integrable n).aestronglyMeasurable)
  have b (n) : ∀ᵐ s ∂clockVol, ‖deficit ps J f n s‖≤f s*(T+M^2) := by
    filter_upwards [d₁.finite,d₁.positive] with s p q
    rw [deficit,Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    have r := weight_bound ps n s
    exact max_le (mul_nonneg q (r.1.trans r.2))
      ((sub_le_self _ (p n)).trans (mul_le_mul_of_nonneg_left r.2 q))
  refine ⟨fun n => (a.mul_const _).mono' (m n) (b n),?_⟩
  rw [←integral_zero (μ:=clockVol.restrict S) (G:=ℝ)]
  apply tendsto_integral_of_dominated_convergence (fun s => f s*(T+M^2))
    (fun n => (m n).restrict) (a.mul_const _).restrict (fun n => ae_restrict_of_ae (b n))
  apply ae_restrict_of_ae
  filter_upwards [d₁.lower,d₁.positive,d₁.finite,ae_restrict_mem measurableSet_Ioc] with s u p i z
  simp only [deficit,weights,trim_eq (Ioc_subset_Icc_self z)]
  exact u.error p i
end LowerClock

end

/-! ## Passing lower bounds through a weakly converging clock -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average

variable {J : ℕ → ℝ → ℝ} {f g b₀ : ℝ → ℝ} {B : ℝ} {S : Set ℝ}

namespace LowerClock
variable (d₁ : LowerClock ps J f) (cl : Clocks ps τ μ)
include d₁

include cl in
theorem compare (a : Integrable f clockVol) (i : MeasurableSet S)
    (h : ∀ n,(∫ s in S,J n s ∂clockVol)≤B) :
    (∫ s in S,f s*deriv τ s ∂clockVol)≤B := by
  obtain ⟨r,u⟩ := d₁.approx a S
  have q := (cl.weak_sets a i).sub u
  rw [sub_zero] at q
  apply le_of_tendsto q
  refine Eventually.of_forall fun n => ?_
  have j : Integrable (fun s => f s*weights ps n s) clockVol :=
    a.mul_bdd (weights_ct ps n).aestronglyMeasurable (c:=T+M^2)
      (Eventually.of_forall fun s => by
        have z := weight_bound ps n s
        rw [Real.norm_eq_abs,abs_of_nonneg z.1];exact z.2)
  rw [←integral_sub j.restrict (r n).restrict]
  refine le_trans (integral_mono (j.restrict.sub (r n).restrict) (d₁.integrable n).restrict ?_) (h n)
  intro s
  exact sub_le_comm.mp (le_max_right 0 _)

theorem cap (k : ℕ) : LowerClock ps J (fun s => min (f s) k) :=
  ⟨d₁.integrable,d₁.finite,d₁.meas.inf aestronglyMeasurable_const,
    d₁.positive.mono fun _ p => le_min p (Nat.cast_nonneg _),
    d₁.lower.mono fun _ v => v.mono (min_le_left _ _)⟩

include cl in
theorem transfer (i : MeasurableSet S) (h : ∀ n,(∫ s in S,J n s ∂clockVol)≤B) :
    IntegrableOn (fun s => f s*deriv τ s) S clockVol ∧
    (∫ s in S,f s*deriv τ s ∂clockVol)≤B := by
  let F (n : ℕ) (s : ℝ) := min (f s) n
  have a (n) : Integrable (F n) clockVol := by
    refine (integrable_const (n:ℝ)).mono' (d₁.cap n).meas ?_
    filter_upwards [(d₁.cap n).positive] with x p
    rw [Real.norm_eq_abs,abs_of_nonneg p]
    exact min_le_right _ _
  apply real_fatou (J:=fun n s => F n s*deriv τ s) _ _ _ (fun n => (d₁.cap n).compare cl (a n) i h)
  · intro n
    exact ((a n).mul_bdd (measurable_deriv _).aestronglyMeasurable (c:=T+M^2)
      (cl.speed_range.mono fun s b => by
        rw [Real.norm_eq_abs,abs_of_nonneg b.1];exact b.2)).restrict
  · intro n
    exact ae_restrict_of_ae (((d₁.cap n).positive.and cl.speed_range).mono
      fun _ r => mul_nonneg r.1 r.2.1)
  exact Eventually.of_forall fun s => tendsto_const_nhds.congr' (by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f s))] with n z
    simp only [F,min_eq_left z])
end LowerClock

end

/-! ## Limit costs on measurable time intervals -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average

variable {J : ℕ → ℝ → ℝ} {f g b₀ : ℝ → ℝ} {B : ℝ} {S : Set ℝ}

namespace LowerClock
variable (d₁ : LowerClock ps J f) (cl : Clocks ps τ μ)
include d₁

theorem sub (k : Tendsto j atTop atTop) :
    LowerClock (k₁:=k₁ ∘ j) (fun n => ps (j n)) (fun n => J (j n)) f :=
  ⟨fun n => d₁.integrable (j n), d₁.finite.mono fun _ i n => i (j n),d₁.meas,d₁.positive,
    d₁.lower.mono fun _ l r o => l (j ∘ r) (k.comp o)⟩

include cl

theorem lower_bound (i : MeasurableSet S) (b : B<(∫ s in S,f s*deriv τ s ∂clockVol)) :
    ∀ᶠ n in atTop,B<(∫ s in S,J n s ∂clockVol) := by
  by_contra! y
  choose j m z using frequently_atTop.mp y
  have k := tendsto_atTop_mono m tendsto_id
  exact b.not_ge ((d₁.sub k).transfer (cl.subsequence k) i z).2

theorem full (h : ∀ n,(∫ s,J n s ∂clockVol)≤B) :
    Integrable (fun s => f s*deriv τ s) clockVol ∧
    (∫ s,f s*deriv τ s ∂clockVol)≤B := by
  simpa only [IntegrableOn,Measure.restrict_univ] using
    d₁.transfer cl MeasurableSet.univ (B:=B) (by simpa only [Measure.restrict_univ] using h)
end LowerClock

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.LowerAt.error
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.real_fatou
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.LowerClock.approx
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.LowerClock.transfer
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.LowerClock.lower_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.LowerClock.full
