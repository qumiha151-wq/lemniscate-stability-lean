import LengthGrowth.LongChords.ZeroCrossing

/-! # Retention at positive stress -/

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

theorem minus_measure : MeasurePreserving (fun x : ℝ => -x) volume volume := by
  refine ⟨measurable_neg,?_⟩
  ext s i
  rw [Measure.map_apply measurable_neg i]
  simpa using Real.volume_preimage_mul_left (show (-1:ℝ)≠0 by norm_num) s

theorem flip_measure (a : ℝ) : MeasurePreserving (fun x => a-x) volume volume := by
  simpa only [Function.comp_def,sub_eq_add_neg] using
    (measurePreserving_add_left volume a).comp minus_measure

theorem levy_pass (l : 0<k) (i : 0<h)
    (p : ∀ n,Continuous (X₀ n)) (j : ∀ n x,0≤X₀ n x)
    (w : ∀ᵐ x : ℝ,Tendsto (fun n => X₀ n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => levy k (X₀ n) h) atTop (𝓝 (levy k f h)) := by
  apply box_pass (B:=2/k) i
  · exact fun n => (cost_continuous l.le).comp ((p n).div_const h)
  · intro n x
    obtain ⟨u,v⟩ := split_bounds l (div_nonneg (j n x) i.le)
    rw [abs_of_nonneg u]
    exact v
  filter_upwards [w] with x a
  exact ((cost_continuous l.le).tendsto _).comp (a.div_const h)

theorem tsize (d) {a b : ℕ → ℝ} (i : Tendsto a atTop (𝓝 x)) (j : Tendsto b atTop (𝓝 y)) :
    Tendsto (fun n => size d (a n) (b n)) atTop (𝓝 (size d x y)) :=
  (((i.pow 2).add (j.pow 2)).add_const (d^2)).sqrt

theorem weight_pass (l : 0<k) (e : 0<d) (i : 0<h)
    (u : 0<m) (r : Tendsto ξ₀ atTop (𝓝 m))
    (p : ∀ n,Continuous (X₀ n)) (q : ∀ n,Continuous (Y₀ n))
    {φ : ℕ → ℝ}
    (t : Tendsto (fun n => X₀ n (φ n)) atTop (𝓝 (f w)) ∧
      Tendsto (fun n => Y₀ n (φ n)) atTop (𝓝 (g w)))
    (v : ∀ᵐ y : ℝ,Tendsto (fun n => X₀ n (φ n+y)) atTop (𝓝 (f (w+y))) ∧
      Tendsto (fun n => Y₀ n (φ n+y)) atTop (𝓝 (g (w+y)))) :
    Tendsto (fun n => weight k d (ξ₀ n) (X₀ n) (Y₀ n) h (φ n)) atTop
      (𝓝 (weight k d m f g h w)) := by
  have a (n) := csides (p n) (q n) d (ξ₀ n) (φ n)
  have b := minus_measure.quasiMeasurePreserving.ae v
  have z := (flip_measure h).quasiMeasurePreserving.ae v
  refine Tendsto.sub (Tendsto.add (levy_pass l i (fun n => (a n).1) (fun _ _ => size_nn ..) ?_)
    (levy_pass l i (fun n => (a n).2) (fun _ _ => size_nn ..) ?_)) ?_
  · filter_upwards [v] with y j
    exact tsize (d*y) ((j.1.sub t.1).div r u.ne') ((j.2.sub t.2).div r u.ne')
  · filter_upwards [b] with y j
    simp only [back,sub_eq_add_neg] at *
    exact tsize (d*y) ((t.1.sub j.1).div r u.ne') ((t.2.sub j.2).div r u.ne')
  apply box_pass (B:=2/k) i
  · intro n
    exact (cface l e (p n) (q n) (ξ₀ n) h).comp (continuous_const.sub continuous_id')
  · intro n x
    unfold face
    rw [abs_of_nonneg (plus_range l _ _ _).1]
    exact (plus_range l _ _ _).2
  filter_upwards [b,z] with y j m₀
  have j₁ := (m₀.1.sub j.1).div (r.mul_const h) (mul_pos u i).ne'
  have j₂ := (m₀.2.sub j.2).div (r.mul_const h) (mul_pos u i).ne'
  have o (x) : x-y+h=x+(h-y) := by ring
  simp only [face,rate,o]
  simpa only [sub_eq_add_neg,Pi.div_apply] using! tplus l e j₁ j₂
end Cap

end

/-! ## Retention of the full local weight at positive stress -/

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

theorem test_ct (l : 0<k) (e : 0<d) (i : 0<h) (z₂ : Cohort ps c)
    (n : ℕ) (y : s∈unitSeg) : Continuous (Finite.test z₂ k d n s h) :=
  (cboth l e (continuousOn_univ.mp (slice_ct (position_ct z₂ first n) y))
    (continuousOn_univ.mp (slice_ct (position_ct z₂ Geometry.second n) y))
    (mass_pos (ps n) s) i).2

theorem test_cap (l : 0<k) (e : 0<d) (i : 0<h) (z₂ : Cohort ps c)
    (n : ℕ) (y : s∈unitSeg) (x) : Finite.test z₂ k d n s h x∈Icc 0 (4/k) :=
  weight_range l e i (continuousOn_univ.mp (slice_ct (position_ct z₂ first n) y))
    (continuousOn_univ.mp (slice_ct (position_ct z₂ Geometry.second n) y)) _ _

theorem retain (l : 0<k) (e : 0<d) (i : 0<h) (v : Visit z₁ τ μ Y₁ Y₂ σ s D)
    (z : 0<N (fieldX μ Y₁ Y₂ s x) (fieldY μ Y₁ Y₂ s x)) {φ : ℕ → ℝ}
    (p : Tendsto φ atTop (𝓝 x)) :
    Tendsto (fun n => Finite.test z₁ k d n (σ n) h (φ n)) atTop
      (𝓝 (target k d h μ Y₁ Y₂ s x)) := by
  obtain ⟨a,b⟩ := v.convergence
  have f := finite_mass v.limit tendsto_id v.mem v.seq v.approaches
  apply weight_pass (X₀:=fun n => z₁.X first n (σ n))
    (Y₀:=fun n => z₁.X Geometry.second n (σ n)) l e i v.regular.mass f
    (fun n => continuousOn_univ.mp (slice_ct (position_ct z₁ first n) (v.seq n)))
    (fun n => continuousOn_univ.mp (slice_ct (position_ct z₁ Geometry.second n) (v.seq n)))
    (v.local_position a b p z)
  filter_upwards [(measurePreserving_add_left volume x).quasiMeasurePreserving.ae
    (positive_line v.regular)] with y t
  exact v.local_position a b (p.add_const y) t

theorem target_cap (l : 0<k) (e : 0<d) (i : 0<h) (v : Visit z₁ τ μ Y₁ Y₂ σ s D) :
    ∀ᵐ x ∂sliceVol,target k d h μ Y₁ Y₂ s x∈Icc 0 (4/k) := by
  filter_upwards [v.regular.nz] with x z
  exact isClosed_Icc.mem_of_tendsto (retain l e i v z (φ:=fun _ => x) tendsto_const_nhds)
    (Eventually.of_forall fun n => test_cap l e i z₁ n (v.seq n) x)

theorem local_weight (l : 0<k) (e : 0<d) (i : 0<h) (v : Visit z₁ τ μ Y₁ Y₂ σ s D) :
    LowerWeight (fun n => Finite.test z₁ k d n (σ n) h)
      (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s) (target k d h μ Y₁ Y₂ s) := by
  refine ⟨fun n => test_ct l e i z₁ n (v.seq n),fun n x => (test_cap l e i z₁ n (v.seq n) x).1,
    (target_slice l e i v.limit v.mem).aestronglyMeasurable,
    (target_cap l e i v).mono (fun _ z => z.1),?_⟩
  exact Eventually.of_forall fun _ p _ _ r =>
    below_moving (fun _ u _ y => retain l e i (v.sub u) p y) r
end Cap

end

/-! ## The fixed-scale variational lower bound through possible jumps -/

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

def atLoss (k d : ℝ) (τ μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s h : ℝ) :=
  item μ Y₁ Y₂ (target k d h μ Y₁ Y₂) s*deriv τ s

theorem loss_eq_charge (z₂ : Cohort ps c) (k d n s h) :
    Finite.loss z₂ k d n s h=chargeAt (z₂.smooth n) (Finite.test z₂ k d n s h) s := by
  rw [chargeAt,mul_comm,←total_scale]
  unfold Finite.loss pair total paid
  congr 1
  funext x
  ring

theorem loss_nn (l : 0<k) (e : 0<d) (i : 0<h) (z₂ : Cohort ps c) (n) (q : s∈unitSeg) :
    0≤Finite.loss z₂ k d n s h := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro x _
  let u := Angular.frameAt z₂ first n s q
  exact mul_nonneg (test_cap l e i z₂ n q x).1 (mul_nonneg ((ps n).speed_bounds s).1
    (mul_nonneg (u.pg' x).le (sq_nonneg _)))

theorem pay (l : 0<k) (e : 0<d) (i : 0<h) (a : Limit z₁ τ μ Y₁ Y₂) :
    Payment z₁ τ μ Y₁ Y₂ (target k d h μ Y₁ Y₂)
      (fun n s => Finite.test z₁ k d n s h) (fun n s => Finite.loss z₁ k d n s h) := by
  refine ⟨fun n => (first_ct (Finite.loss_ct z₁ l e n) i).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self,?_,version l e i a,?_⟩
  · filter_upwards [on_clock] with s x n
    exact ⟨loss_nn l e i z₁ n x,(loss_eq_charge z₁ k d n s h).ge⟩
  exact Eventually.of_forall fun _ _ _ _ _ v => local_weight l e i v

theorem paid_lower (l : 0<k) (e : 0<d) (i : 0<h) (a : Limit z₁ τ μ Y₁ Y₂)
    (o : Strip t s) (r : B<during t s (atLoss k d τ μ Y₁ Y₂) h) :
    ∀ᶠ n in atTop,B<during t s (Finite.loss z₁ k d n) h := by
  have j := (pay l e i a).lower_bound a (S:=Ioc t s) (B:=B) measurableSet_Ioc
  simp only [clock_read o] at j
  exact j r
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.weight_pass
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.retain
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.local_weight
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.pay
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.paid_lower
