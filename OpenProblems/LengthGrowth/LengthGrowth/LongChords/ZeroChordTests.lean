import LengthGrowth.LongChords.ZeroFinite

/-! # Moving tests with a BV position and no speed floor -/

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

theorem major_shift (i : Major A f g) (h) :
    Major A (fun x => f (x+h)) (fun x => g (x+h)-g h) := by
  refine ⟨fun {x y} w => ?_,by simp,fun x => ?_⟩
  · rw [sub_sub_sub_cancel_right]
    exact i.diff (add_le_add_left w _)
  rw [sub_sub_sub_cancel_right,show x+1+h=x+h+1 by ring]
  exact i.shift _

theorem major_div (i : Major A f g) (r : 0<h) (z : h≤a) :
    Major (A/h) (fun x => f x/a) (fun x => g x/a) := by
  have p := r.trans_le z
  refine ⟨fun {x y} w => ?_,by simp [i.start],fun x => ?_⟩
  · rw [←sub_div,←sub_div,abs_div,abs_of_pos p]
    exact div_le_div_of_nonneg_right (i.diff w) p.le
  rw [←sub_div]
  have n : 0≤A := (sub_nonneg.mpr (i.mono (show x≤x+1 by linarith))).trans (i.shift x)
  exact (div_le_div_of_nonneg_right (i.shift _) p.le).trans (div_le_div_of_nonneg_left n r z)

def forceVariation (k d c A h : ℝ) := (3/k)/d^2*((A+A)/(c*h)+(A+A)/(c*h))

theorem force_bv (l : 0<k) (e : 0<d) (i : 0<h) (r : 0<c) (s : c≤m)
    (p : BV A B f) (q : BV A B g) :
    BV (forceVariation k d c A h) (1/k/d) (force k d m f g h) := by
  obtain ⟨u,y⟩ := p.control
  obtain ⟨v,z⟩ := q.control
  let X x := (u (x+h)-u h+u x)/(m*h)
  let Y x := (v (x+h)-v h+v x)/(m*h)
  have j : Major ((A+A)/(c*h)) (rate m h f) X :=
    major_div ((major_shift y h).sub y) (mul_pos r i) (by gcongr)
  have w : Major ((A+A)/(c*h)) (rate m h g) Y :=
    major_div ((major_shift z h).sub z) (mul_pos r i) (by gcongr)
  refine ⟨per_force p.periodic q.periodic _ _ _ _,fun _ => grad_cap l e _ _,
    fun x => (3/k)/d^2*(X x+Y x),fun {x y} b => ?_,by rw [j.start,w.start];ring,fun x => ?_⟩
  · rw [←mul_sub,add_sub_add_comm]
    exact (grad_lip l e _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add (j.diff b) (w.diff b)) (by positivity))
  rw [←mul_sub,add_sub_add_comm]
  exact mul_le_mul_of_nonneg_left (add_le_add (j.shift x) (w.shift x)) (by positivity)

def testFn (k d m h : ℝ) (f g : ℝ → ℝ) := Balance.adj h (force k d m f g h)

theorem test_bv (l : 0<k) (e : 0<d) (i : 0<h) (r : 0<c) (s : c≤m)
    (p : BV A B f) (q : BV A B g) :
    BV ((forceVariation k d c A h+forceVariation k d c A h)/h)
      ((1/k/d+1/k/d)/h) (testFn k d m h f g) := by
  have a := force_bv l e i r s p q
  obtain ⟨u,j⟩ := a.control
  refine ⟨Balance.adj_loop a.periodic h,fun x => ?_,?_⟩
  · rw [testFn,Balance.adj,abs_div,abs_of_pos i]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (a.bound _) (a.bound _))) i.le
  refine ⟨fun x => (u (x-h)-u (-h)+u x)/h,?_⟩
  simpa only [testFn,Balance.adj,sub_eq_add_neg] using! major_div ((major_shift j (-h)).sub j) i le_rfl
end Cap

end

/-! ## Moving observations of the position, up to null sets on the line -/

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

theorem finite_lower (z₂ : Cohort ps c) (n) (i : s∈unitSeg) : c≤sampleMass (ps n) s := by
  have u := (ps n).within i
  rw [sampleMass,regularized _ u.1]
  apply ((z₂.base n).low _ u).trans
  refine le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ?_)
  rw [←len _ u.1]
  exact intervalIntegral.integral_nonneg (dataAt (ps n) ((ps n).phys s)).period.le
    (fun x _ => ((dataAt (ps n) ((ps n).phys s)).speed x).le)

theorem finite_mass (a : Limit z₁ τ μ Y₁ Y₂) (t : Tendsto j₁ atTop atTop)
    (u : s∈unitSeg) (v : ∀ n,σ n∈unitSeg) (w : Tendsto σ atTop (𝓝 s)) :
    Tendsto (fun n => sampleMass (ps (j₁ n)) (σ n)) atTop (𝓝 (μ s)) := by
  have y := (a.sub t).masses.tendsto_comp (a.mu_ct s u)
    (tendsto_nhdsWithin_iff.mpr ⟨w,Eventually.of_forall v⟩)
  exact y.congr' (Eventually.of_forall fun n => (Angular.mass_reads z₁ _ (v n)).symm)

theorem observed (a : Trace A B X F) (t : Tendsto j₁ atTop atTop)
    (u : s∈unitSeg) (v : ∀ n,σ n∈unitSeg) (w : Tendsto σ atTop (𝓝 s)) :
    ∃ r : ℕ → ℕ,StrictMono r ∧ ∀ᵐ x : ℝ,
      Tendsto (fun n => X (j₁ (r n)) (σ (r n)) x) atTop (𝓝 (canon F s x)) := by
  obtain ⟨r,l,f,q,d⟩ := bv_selection (fun i => a.finite (j₁ i) _ (v i))
  have h := l.tendsto_atTop
  have i : EqOn (prim f) (prim (F s)) unitSeg := fun x k =>
    tendsto_nhds_unique (bv_prim (fun n => a.finite (j₁ (r n)) _ (v _)) d k)
      (a.reads (t.comp h) u (fun _ => v _) (w.comp h) x k)
  have j : Function.rightLim f=canon F s :=
    right_eq q (a.bv _ u) (bv_unique q (a.bv _ u) i)
  refine ⟨r,l,?_⟩
  rw [←j]
  filter_upwards [q.version_ae] with x z
  rw [z];exact d x

theorem together (a : Trace A B X F) (b : Trace A B Y G) (t : Tendsto j₁ atTop atTop)
    (u : s∈unitSeg) (v : ∀ n,σ n∈unitSeg) (w : Tendsto σ atTop (𝓝 s)) :
    ∃ r : ℕ → ℕ,StrictMono r ∧ ∀ᵐ x : ℝ,
      Tendsto (fun n => X (j₁ (r n)) (σ (r n)) x) atTop (𝓝 (canon F s x)) ∧
      Tendsto (fun n => Y (j₁ (r n)) (σ (r n)) x) atTop (𝓝 (canon G s x)) := by
  obtain ⟨r,l,f⟩ := observed a t u v w
  obtain ⟨m,h,g⟩ := observed b (t.comp l.tendsto_atTop) u
    (σ:=σ ∘ r) (fun _ => v _) (w.comp l.tendsto_atTop)
  refine ⟨r ∘ m,l.comp h,?_⟩
  filter_upwards [f,g] with x d e
  exact ⟨d.comp h.tendsto_atTop,e⟩
end Cap

end

/-! ## Almost-everywhere convergence of shifted chord tests -/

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

section
set_option maxHeartbeats 80000
variable {ι : Type*} {p₁ : Filter ι} {x₁ x₂ : ι → ℝ}
theorem tgrad (l : 0<k) (e : 0<d) (i : Tendsto x₁ p₁ (𝓝 x)) (j : Tendsto x₂ p₁ (𝓝 y)) :
    Tendsto (fun t => grad k d (x₁ t) (x₂ t)) p₁ (𝓝 (grad k d x y)) :=
  by
    have u : Tendsto (fun t => size d (x₁ t) (x₂ t)) p₁ (𝓝 (size d x y)) :=
      (((i.pow 2).add (j.pow 2)).add_const (d^2)).sqrt
    have w := ((cap_derivatives l.le (size_pos e x y)).2.continuousAt.tendsto.comp u).mul i
    exact w.div u (size_pos e _ _).ne'

theorem tphi (l : 0<k) (i : Tendsto x₁ p₁ (𝓝 x)) (j : Tendsto x₂ p₁ (𝓝 y)) (d) :
    Tendsto (fun t => phi k d (x₁ t) (x₂ t)) p₁ (𝓝 (phi k d x y)) :=
  by
    have u : Tendsto (fun t => size d (x₁ t) (x₂ t)) p₁ (𝓝 (size d x y)) :=
      (((i.pow 2).add (j.pow 2)).add_const (d^2)).sqrt
    exact ((cap_continuous l.le).tendsto _).comp u

theorem tplus (l : 0<k) (e : 0<d) (i : Tendsto x₁ p₁ (𝓝 x)) (j : Tendsto x₂ p₁ (𝓝 y)) :
    Tendsto (fun t => plus k d (x₁ t) (x₂ t)) p₁ (𝓝 (plus k d x y)) :=
  (tphi l i j d).add (((tgrad l e i j).mul i).add ((tgrad l e j i).mul j))
end

theorem ae_rate (i : 0<h) (u : 0<m) (r : Tendsto ξ₀ atTop (𝓝 m))
    (p : ∀ᵐ x : ℝ,Tendsto (fun n => X₀ n x) atTop (𝓝 (f x))) :
    ∀ᵐ x : ℝ,Tendsto (fun n => rate (ξ₀ n) h (X₀ n) x) atTop (𝓝 (rate m h f x)) := by
  filter_upwards [p,(measurePreserving_add_right volume h).quasiMeasurePreserving.ae p] with x a b
  exact (b.sub a).div (r.mul_const h) (mul_pos u i).ne'

theorem ae_test (l : 0<k) (e : 0<d) (i : 0<h) (u : 0<m) (r : Tendsto ξ₀ atTop (𝓝 m))
    (p : ∀ᵐ x : ℝ,Tendsto (fun n => X₀ n x) atTop (𝓝 (f x)) ∧
      Tendsto (fun n => Y₀ n x) atTop (𝓝 (g x))) :
    ∀ᵐ x : ℝ,Tendsto (fun n => testFn k d (ξ₀ n) h (X₀ n) (Y₀ n) x) atTop
      (𝓝 (testFn k d m h f g x)) := by
  have t : ∀ᵐ x : ℝ,Tendsto (fun n => force k d (ξ₀ n) (X₀ n) (Y₀ n) h x) atTop
      (𝓝 (force k d m f g h x)) := by
    filter_upwards [ae_rate i u r (p.mono fun _ z => z.1),
      ae_rate i u r (p.mono fun _ z => z.2)] with x a b
    exact tgrad l e a b
  filter_upwards [t,(measurePreserving_add_right volume (-h)).quasiMeasurePreserving.ae t] with x a b
  simpa only [sub_eq_add_neg,testFn,Balance.adj] using! (b.sub a).div_const h
end Cap

end

/-! ## Moving tests from the bending chord -/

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

def movingTest (k d h : ℝ) (n : ℝ → ℝ) (F G : ℝ → ℝ → ℝ) (s) :=
  testFn k d (n s) h (F s) (G s)

theorem joint_test (l : 0<k) (e : 0<d) (_i : 0<h)
    (a : Track unitSeg n (fun _ => h) F) (b : Track unitSeg n (fun _ => h) G) :
    ContinuousOn (Function.uncurry (movingTest k d h n F G)) (unitSeg ×ˢ univ) := by
  have f : ContinuousOn (fun z : ℝ × ℝ => z.2-h) (unitSeg ×ˢ univ) :=
    continuousOn_snd.sub continuousOn_const
  exact ((a.longer.force_ct b.longer l e f).sub
    (a.longer.force_ct b.longer l e continuousOn_snd)).div_const _

set_option maxHeartbeats 130000 in
theorem test_rule (l : 0<k) (e : 0<d) (i : 0<h) (a : Limit z₁ τ μ Y₁ Y₂)
    (p : Trace (limitSize c M) A X F) (q : Trace (limitSize c M) A Y G)
    (v : ∀ n,ContinuousOn (Function.uncurry (X n)) (unitSeg ×ˢ univ))
    (w : ∀ n,ContinuousOn (Function.uncurry (Y n)) (unitSeg ×ˢ univ)) :
    Tests ((forceVariation k d c (limitSize c M) h+forceVariation k d c (limitSize c M) h)/h)
      ((1/k/d+1/k/d)/h) (fun n => movingTest k d h (sampleMass (ps n)) (X n) (Y n))
        (movingTest k d h μ (canon F) (canon G)) := by
  have b (n) := (actual_run z₁ n).track i
  have z (n) := joint_test l e i ((b n).loaded (v n)) ((b n).loaded (w n))
  have b₀ := (z₁.base 0).pos
  have r n s u := test_bv l e i b₀ (finite_lower z₁ n (s:=s) u) (p.finite n _ u) (q.finite n _ u)
  have t s u := test_bv l e i b₀ (positive_mass a (s:=s) u) (p.canon.bv _ u) (q.canon.bv _ u)
  refine ⟨fun n => (z n).mono (prod_mono (Subset.refl _) (subset_univ _)),
    fun n _ u => continuousOn_univ.mp (slice_ct (z n) u),r,t,?_⟩
  intro j k s u σ y g
  have m := finite_mass a k u y g
  apply subseq_limit
  intro b r₀
  obtain ⟨c,l₁,f₁⟩ := together p q (k.comp r₀) u (σ:=σ ∘ b) (fun _ => y _) (g.comp r₀)
  refine ⟨c,bv_gap (fun n => r (j (b (c n))) _ (y _)) (t s u) ?_⟩
  exact ae_restrict_of_ae (ae_test l e i (a.pos u) (m.comp (r₀.comp l₁.tendsto_atTop)) f₁)
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.force_bv
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.test_bv
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.together
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.finite_mass
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.ae_test
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.tplus
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.test_rule
