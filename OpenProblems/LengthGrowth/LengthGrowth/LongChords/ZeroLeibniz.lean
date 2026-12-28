import LengthGrowth.LongChords.ZeroCap

/-! # Leibniz rules and the two end contributions -/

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

variable {F G : ℝ → ℝ → ℝ} {S : Set ℝ}

theorem slice_ct {E : Type*} [TopologicalSpace E] {H : E → ℝ → ℝ} {D : Set E} {x : E}
    (i : ContinuousOn (Function.uncurry H) (D ×ˢ S)) (p : x∈D) :
    ContinuousOn (H x) S :=
  i.comp (continuousOn_const.prodMk continuousOn_id) (fun _ q => ⟨p,q⟩)

theorem param {E : Type*} [TopologicalSpace E] {H : E → ℝ → ℝ} {D : Set E}
    {g : E → ℝ} (i : ContinuousOn (Function.uncurry H) (D ×ˢ univ))
    (p : ContinuousOn g D) (a : ℝ) :
    ContinuousOn (fun x => ∫ y in a..g x,H x y) D := by
  rw [continuousOn_iff_continuous_domRestrict]
  have j : Continuous (Function.uncurry (fun (x : D) => H x.val)) :=
    i.comp_continuous (continuous_fst.subtype_val.prodMk continuous_snd) (fun x => ⟨x.1.property,trivial⟩)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous j
    (continuousOn_iff_continuous_domRestrict.mp p)

theorem fixed (w : a≤b) (i : S∈𝓝 t)
    (c : ContinuousOn (Function.uncurry F) (S ×ˢ Icc a b))
    (e : ContinuousOn (Function.uncurry G) (S ×ˢ Icc a b))
    (p : ∀ s∈S,∀ y∈Icc a b,HasDerivAt (fun x => F x y) (G s y) s) :
    HasDerivAt (fun x => ∫ y in a..b,F x y) (∫ y in a..b,G t y) t := by
  obtain ⟨u,v,_,j,k⟩ := exists_Icc_mem_subset_of_mem_nhds i
  have z := mem_of_mem_nhds i
  have f (s) (l : s∈S) : Integrable (F s) (volume.restrict (Ioc a b)) :=
    ((slice_ct c l).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  obtain ⟨r,h⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (e.mono (prod_mono k (Subset.refl _)))
  simp only [intervalIntegral.integral_of_le w]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G)
    (bound:=fun _ => r) j (Filter.eventually_of_mem i fun s l => (f s l).aestronglyMeasurable)
    (f t z) (((slice_ct e z).integrableOn_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
    ?_ (integrableOn_const (measure_Ioc_lt_top.ne)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy s l
    exact h (s,y) ⟨l,Ioc_subset_Icc_self hy⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy s l
  exact p _ (k l) _ (Ioc_subset_Icc_self hy)
end Cap

end

/-! ## Leibniz rule including the moving end -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {F G : ℝ → ℝ → ℝ} {S : Set ℝ}

theorem upper (w : a≤t) (i : S∈𝓝 t)
    (c : ContinuousOn (Function.uncurry F) (S ×ˢ univ))
    (e : ContinuousOn (Function.uncurry G) (S ×ˢ Icc a t))
    (p : ∀ s∈S,∀ y∈Icc a t,HasDerivAt (fun x => F x y) (G s y) s) :
    HasDerivAt (fun x => ∫ y in a..x,F x y) (F t t+(∫ y in a..t,G t y)) t := by
  have f := fixed w i (c.mono (prod_mono (Subset.refl _) (subset_univ _))) e p
  let H (x y : ℝ) := F x (t+(x-t)*y)
  have j : ContinuousOn (Function.uncurry H) (S ×ˢ univ) :=
    c.comp (continuousOn_fst.prodMk (continuousOn_const.add
      ((continuousOn_fst.sub continuousOn_const).mul continuousOn_snd))) fun _ u => ⟨u.1,trivial⟩
  have l := (param (g:=fun _ => 1) j continuousOn_const 0).continuousAt i
  have g : Tendsto (fun x => ∫ y in (0:ℝ)..1,H x y) (𝓝[≠] t) (𝓝 (F t t)) := by
    have r : (∫ y in (0:ℝ)..1,H t y)=F t t := by simp [H]
    rw [←r]
    exact l.tendsto.mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  apply (g.add (hasDerivAt_iff_tendsto_slope.mp f)).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds i,self_mem_nhdsWithin] with x hx v
  have u : x-t≠0 := sub_ne_zero.mpr (by exact v)
  have b := continuousOn_univ.mp (slice_ct c hx)
  rw [slope_def_field,slope_def_field]
  dsimp only [H]
  rw [intervalIntegral.integral_comp_add_mul (F x) u,smul_eq_mul,
    mul_zero,add_zero,mul_one,add_sub_cancel,←div_eq_inv_mul,←add_div,
    ←intervalIntegral.integral_interval_sub_left (b.intervalIntegrable a x)
      (b.intervalIntegrable a t)]
  ring
end Cap

end

/-! ## Averages over a moving interval -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

def box (h : ℝ) (f : ℝ → ℝ) := (∫ t in (0:ℝ)..h,f t)/h

theorem box_total (i : 0<h) (f) : box h f=total (fun t => f (h*t)) := by
  rw [box,total,intervalIntegral.integral_comp_mul_left f i.ne',
    mul_zero,mul_one,smul_eq_mul,div_eq_inv_mul]

theorem box_mono (i : 0<h) (p : Continuous f) (q : Continuous g)
    (u : ∀ t∈Icc 0 h,f t≤g t) : box h f≤box h g :=
  div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on i.le
    (p.intervalIntegrable ..) (q.intervalIntegrable ..) u) i.le

theorem box_const (i : 0<h) (a) : box h (fun _ => a)=a := by
  rw [box_total i,total];simp

theorem box_add (p : Continuous f) (q : Continuous g) (h) :
    box h (fun x => f x+g x)=box h f+box h g := by
  unfold box
  rw [intervalIntegral.integral_add (p.intervalIntegrable ..) (q.intervalIntegrable ..),add_div]

theorem box_sub (p : Continuous f) (q : Continuous g) (h) :
    box h (fun x => f x-g x)=box h f-box h g := by
  unfold box
  rw [intervalIntegral.integral_sub (p.intervalIntegrable ..) (q.intervalIntegrable ..),sub_div]

theorem box_rev (f h) : box h (fun x => f (h-x))=box h f := by
  unfold box
  rw [intervalIntegral.integral_comp_sub_left f,sub_zero,sub_self]

theorem box_range (i : 0<h) (p : Continuous f) (b : ∀ x∈Icc 0 h,f x∈Icc a B) :
    box h f∈Icc a B := by
  exact ⟨(box_const i a).ge.trans (box_mono i continuous_const p fun x l => (b x l).1),
    (box_mono i p continuous_const fun x l => (b x l).2).trans_eq (box_const i B)⟩

theorem box_ct {E : Type*} [TopologicalSpace E] {H : E → ℝ → ℝ} {D : Set E}
    {g : E → ℝ} (j : ContinuousOn (Function.uncurry H) (D ×ˢ univ))
    (p : ContinuousOn g D) (b : ∀ x∈D,g x≠0) :
    ContinuousOn (fun x => box (g x) (H x)) D := (param j p 0).div p b

variable {F G : ℝ → ℝ → ℝ}
theorem dbox (i : 0<h)
    (p : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ univ))
    (q : ContinuousOn (Function.uncurry G) (Ioi 0 ×ˢ univ))
    (e : ∀ s,0<s → ∀ t∈Icc 0 h,HasDerivAt (fun y => F y t) ((F s t-G s t)/s) s) :
    HasDerivAt (fun y => box y (F y)) ((F h h-box h (G h))/h) h := by
  have z : ContinuousOn (Function.uncurry (fun s x => (F s x-G s x)/s)) (Ioi 0 ×ˢ univ) :=
    (p.sub q).div continuousOn_fst fun _ l => ne_of_gt l.1
  have k := upper i.le (Ioi_mem_nhds i) p
    (z.mono (prod_mono (Subset.refl _) (subset_univ (Icc 0 h)))) e
  apply (k.div (hasDerivAt_id' h) i.ne').congr_deriv
  have c := continuousOn_univ.mp (slice_ct p i)
  have d := continuousOn_univ.mp (slice_ct q i)
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    (c.intervalIntegrable ..) (d.intervalIntegrable ..),box]
  field_simp
  ring
end Cap

end

/-! ## Exact antiderivative of the one-sided costs -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

def refund (k : ℝ) (f : ℝ → ℝ) (h) :=
  box h (fun t => PhaseLimit.cap k (f t/h))

def levy (k : ℝ) (f : ℝ → ℝ) (h) :=
  box h (fun t => splitCost k (f t/h))

theorem cap_rate (l : 0<k) (i : 0<h) (p : 0≤u) :
    HasDerivAt (fun s => PhaseLimit.cap k (u/s))
      ((PhaseLimit.cap k (u/h)-splitCost k (u/h))/h) h := by
  rcases p.eq_or_lt with rfl|w
  · simpa [splitCost,PhaseLimit.cap] using hasDerivAt_const h (0:ℝ)
  have k := cap_derivatives l.le (div_pos w i)
  apply (k.1.comp h ((hasDerivAt_const h u).div (hasDerivAt_id' h) i.ne')).congr_deriv
  rw [split_id _ (div_pos w i).le]
  ring

theorem drefund (l : 0<k) (i : 0<h) (p : Continuous f) (q : ∀ t,0≤f t) :
    HasDerivAt (refund k f) ((PhaseLimit.cap k (f h/h)-levy k f h)/h) h := by
  have e : ContinuousOn (fun x : ℝ × ℝ => f x.2/x.1) (Ioi (0:ℝ) ×ˢ univ) :=
    (p.comp continuous_snd).continuousOn.div continuousOn_fst fun _ z => ne_of_gt z.1
  exact dbox (F:=fun a b => PhaseLimit.cap k (f b/a)) (G:=fun a b => splitCost k (f b/a)) i
    ((cap_continuous l.le).comp_continuousOn e)
    ((cost_continuous l.le).comp_continuousOn e) fun _ y t _ => cap_rate l y (q t)

theorem refund_range (l : 0<k) (i : 0<h) (p : Continuous f) :
    refund k f h∈Icc 0 (1/k) :=
  box_range i ((cap_continuous l.le).comp (p.div_const h)) fun _ _ => val_bounds l _

theorem levy_range (l : 0<k) (i : 0<h) (p : Continuous f) (q : ∀ t,0≤f t) :
    levy k f h∈Icc 0 (2/k) :=
  box_range i ((cost_continuous l.le).comp (p.div_const h)) fun t _ =>
    split_bounds l (div_nonneg (q t) i.le)

theorem cost_ct {E : Type*} [TopologicalSpace E] {D : Set E}
    {F : E → ℝ → ℝ} {a : E → ℝ} (l : 0<k)
    (p : ContinuousOn (Function.uncurry F) (D ×ˢ univ)) (q : ContinuousOn a D)
    (b : ∀ x∈D,a x≠0) :
    ContinuousOn (fun x => refund k (F x) (a x)) D ∧
    ContinuousOn (fun x => levy k (F x) (a x)) D := by
  have r : ContinuousOn (fun z : E × ℝ => F z.1 z.2/a z.1) (D ×ˢ univ) :=
    p.div (q.comp continuousOn_fst fun _ j => j.1) fun _ i => b _ i.1
  exact ⟨box_ct (H:=fun x y => PhaseLimit.cap k (F x y/a x))
    ((cap_continuous l.le).comp_continuousOn r) q b,
    box_ct (H:=fun x y => splitCost k (F x y/a x))
      ((cost_continuous l.le).comp_continuousOn r) q b⟩
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.fixed
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.upper
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.dbox
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.drefund
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.cost_ct
