import LengthGrowth.LongChords.ZeroScore

/-! # Measurability of the crossing test -/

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

theorem all_periods {p : ℝ → Prop} (h : ∀ x,∀ n : ℤ,p (x-n • (1:ℝ)) → p x)
    (a : ∀ᵐ x ∂sliceVol,p x) : ∀ᵐ x : ℝ,p x := by
  have r := (ae_restrict_iff' measurableSet_Ioc).mp a
  have b (n : ℤ) : ∀ᵐ x : ℝ,x-n • (1:ℝ)∈Ioc 0 1 → p (x-n • (1:ℝ)) := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right volume (-(n • (1:ℝ)))).quasiMeasurePreserving.ae r
  filter_upwards [ae_all_iff.mpr b] with x y
  obtain ⟨n,v,_⟩ := existsUnique_sub_zsmul_mem_Ioc zero_lt_one x 0
  rw [zero_add] at v
  exact h x n (y n v)

theorem positive_line (a : Regular m f g P₁ P₂) :
    ∀ᵐ x : ℝ,0<N (P₁ x) (P₂ x) := by
  apply all_periods _ a.nz
  intro x n t
  rwa [a.px.sub_zsmul_eq n,a.py.sub_zsmul_eq n] at t

theorem below_moving
    (v : ∀ j : ℕ → ℕ,Tendsto j atTop atTop → ∀ y : ℕ → ℝ,Tendsto y atTop (𝓝 x) →
      Tendsto (fun n => X₀ (j n) (y n)) atTop (𝓝 b))
    (l : k<b) : Below X₀ x k := by
  have y : Tendsto (fun p : ℕ × ℝ => X₀ p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 b) := by
    apply tendsto_iff_seq_tendsto.mpr
    exact fun u t => v _ (tendsto_fst.comp t) _ (tendsto_snd.comp t)
  obtain ⟨f,a,g,r,t⟩ := mem_prod_iff.mp (y.eventually (lt_mem_nhds l))
  obtain ⟨u,w,p,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp r
  filter_upwards [Ioo_mem_nhdsGT p.2] with z i
  filter_upwards [a] with n e q j
  exact le_of_lt (show k<X₀ n q from t (show (n,q)∈f ×ˢ g from
    ⟨e,h ⟨p.1.trans_le j.1,j.2.trans_lt i.2⟩⟩))
end Cap

end

/-! ## Joint measurability of the integrated crossing cost -/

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

section
variable {E : Type*} [MeasurableSpace E] {F G : E → ℝ → ℝ}
  {m₁ w₁ t₁ : E → ℝ}

theorem mbox (i : 0<h) (p : Measurable (Function.uncurry F)) :
    Measurable (fun z => box h (F z)) := by
  simp only [box,intervalIntegral.integral_of_le i.le]
  exact p.stronglyMeasurable.integral_prod_right.measurable.div_const _

theorem mplus (l : 0<k) (e : 0<d) (p : Measurable w₁) (q : Measurable t₁) :
    Measurable (fun z => plus k d (w₁ z) (t₁ z)) := by
  have c : Continuous (fun z : ℝ × ℝ => plus k d z.1 z.2) := cplus l e continuous_fst continuous_snd
  exact c.measurable.comp (p.prodMk q)

theorem mweight (l : 0<k) (e : 0<d) (i : 0<h)
    (p : Measurable (Function.uncurry F)) (q : Measurable (Function.uncurry G))
    (r : Measurable m₁) (j : Measurable w₁) :
    Measurable (fun z => weight k d (m₁ z) (F z) (G z) h (w₁ z)) := by
  have a : Measurable (fun z : E × ℝ => w₁ z.1) := j.comp measurable_fst
  have b : Measurable (fun z : E × ℝ => m₁ z.1) := r.comp measurable_fst
  have f := fun {f₁ : E → ℝ → ℝ} (u : Measurable (Function.uncurry f₁))
    {x : E × ℝ → ℝ} (v : Measurable x) =>
      show Measurable (fun z => f₁ z.1 (x z)) from u.comp (measurable_fst.prodMk v)
  have y := a.add measurable_snd
  have t := a.sub measurable_snd
  have n := t.add_const h
  have w : Measurable (fun z : E × ℝ => d*z.2) := measurable_const.mul measurable_snd
  have u : Measurable (fun z : E × ℝ => side d (m₁ z.1) (F z.1) (G z.1) (w₁ z.1) z.2) :=
    ((((((f p y).sub (f p a)).div b).pow_const 2).add
      ((((f q y).sub (f q a)).div b).pow_const 2)).add (w.pow_const 2)).sqrt
  have v : Measurable (fun z : E × ℝ => back d (m₁ z.1) (F z.1) (G z.1) (w₁ z.1) z.2) :=
    ((((((f p a).sub (f p t)).div b).pow_const 2).add
      ((((f q a).sub (f q t)).div b).pow_const 2)).add (w.pow_const 2)).sqrt
  have z := mplus l e (((f p n).sub (f p t)).div (b.mul_const h))
    (((f q n).sub (f q t)).div (b.mul_const h))
  have c := (cost_continuous l.le).measurable
  exact ((mbox (F:=fun r x => splitCost k (side d (m₁ r) (F r) (G r) (w₁ r) x/h))
    i (c.comp (u.div_const h))).add
      (mbox (F:=fun r x => splitCost k (back d (m₁ r) (F r) (G r) (w₁ r) x/h))
        i (c.comp (v.div_const h)))).sub
    (mbox (F:=fun r x => face k d (m₁ r) (F r) (G r) h (w₁ r-x)) i z)
end
end Cap

end

/-! ## A measurable representative of the limiting charge -/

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

def target (k d h : ℝ) (μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s) :=
  weight k d (μ s) (canon Y₁ s) (canon Y₂ s) h

theorem target_m (l : 0<k) (e : 0<d) (i : 0<h) (a : Limit z₁ τ μ Y₁ Y₂) :
    Measurable (fun z : ℝ × ℝ => target k d h μ Y₁ Y₂ (trim z.1) z.2) := by
  have r : Continuous (fun z : ℝ × ℝ => μ (trim z.1)) :=
    (a.mu_ct.comp_continuous trim_ct trim_mem).comp continuous_fst
  have x := trace_meas a.fst (position_ct z₁ first)
  have y := trace_meas a.snd (position_ct z₁ Geometry.second)
  exact mweight (F:=fun z : ℝ × ℝ => canon Y₁ (trim z.1)) (G:=fun z : ℝ × ℝ => canon Y₂ (trim z.1)) l e i
    (x.comp (measurable_fst.fst.prodMk measurable_snd))
    (y.comp (measurable_fst.fst.prodMk measurable_snd)) r.measurable measurable_snd

theorem version (l : 0<k) (e : 0<d) (i : 0<h) (a : Limit z₁ τ μ Y₁ Y₂) :
    Version τ (target k d h μ Y₁ Y₂) := by
  refine ⟨fun s => target k d h μ Y₁ Y₂ (trim s),target_m l e i a,?_⟩
  filter_upwards [on_clock] with s z _
  rw [trim_eq z]

theorem target_slice (l : 0<k) (e : 0<d) (i : 0<h) (a : Limit z₁ τ μ Y₁ Y₂)
    (q : s∈unitSeg) : Measurable (target k d h μ Y₁ Y₂ s) := by
  have y := (target_m l e i a).comp (measurable_const (a:=s) |>.prodMk (measurable_id (α:=ℝ)))
  simpa only [Function.comp_def,trim_eq q] using! y

theorem box_pass (i : 0<h) (c : ∀ n,Continuous (X₀ n))
    (u : ∀ n x,|X₀ n x|≤B) (w : ∀ᵐ x : ℝ,Tendsto (fun n => X₀ n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => box h (X₀ n)) atTop (𝓝 (box h f)) := by
  simp only [box,intervalIntegral.integral_of_le i.le]
  apply Tendsto.div_const
  exact tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (c n).aestronglyMeasurable) (integrableOn_const (hs:=measure_Ioc_lt_top.ne))
    (fun n => Eventually.of_forall fun x => by rw [Real.norm_eq_abs];exact u _ _)
    (ae_restrict_of_ae w)
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.positive_line
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.below_moving
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.mweight
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.version
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.target_slice
