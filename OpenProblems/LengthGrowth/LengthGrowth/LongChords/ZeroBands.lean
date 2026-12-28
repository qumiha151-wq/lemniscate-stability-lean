import LengthGrowth.LongChords.ZeroIncrement

/-! # Time increments on a band of positive scales -/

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

theorem rect_swap (i : a≤b) (j : t≤s)
    (z : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ Icc t s)) :
    (∫ x in a..b,∫ y in t..s,H x y)=∫ y in t..s,∫ x in a..b,H x y := by
  simp only [intervalIntegral.integral_of_le i,intervalIntegral.integral_of_le j]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (z.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem cint {E : Type*} [TopologicalSpace E] {S : Set E} {H : E → ℝ → ℝ}
    (i : a≤b) (z : ContinuousOn (Function.uncurry H) (S ×ˢ Icc a b)) :
    ContinuousOn (fun x => ∫ y in a..b,H x y) S := by
  let J := fun y => min b (max a y)
  have j : Continuous J := continuous_const.min (continuous_const.max continuous_id')
  have v : ContinuousOn (Function.uncurry (fun x y => H x (J y))) (S ×ˢ univ) :=
    z.comp (continuousOn_fst.prodMk (j.comp continuous_snd).continuousOn) fun _ l =>
      ⟨l.1,le_min i (le_max_left ..),min_le_left ..⟩
  apply (param (g:=fun _ => b) v continuousOn_const a).congr
  intro x _
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le i]
  intro y h
  simp only [J,max_eq_right h.1,min_eq_right h.2]

structure Band (a b : ℝ) : Prop where
  pos : 0<a
  ord : a≤b

namespace Band
variable (r₀ : Band a b)
include r₀

theorem inc : Icc a b ⊆ Ioi 0 := fun _ l => r₀.pos.trans_le l.1
theorem int (p : ContinuousOn f (Ioi 0)) :
    IntervalIntegrable (fun x => f x/x) volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc r₀.ord ((p.mono r₀.inc).div continuousOn_id
    (fun _ h => ne_of_gt (r₀.inc h)))

theorem cong (z : ∀ h,0<h → f h=g h) : logInt a b f=logInt a b g := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le r₀.ord]
  intro h i
  simp only [z h (r₀.inc i)]

theorem add (p : ContinuousOn f (Ioi 0)) (q : ContinuousOn g (Ioi 0)) :
    logInt a b (fun h => f h+g h)=logInt a b f+logInt a b g := by
  simp only [logInt,add_div,intervalIntegral.integral_add (r₀.int p) (r₀.int q)]

theorem sub (p : ContinuousOn f (Ioi 0)) (q : ContinuousOn g (Ioi 0)) :
    logInt a b (fun h => f h-g h)=logInt a b f-logInt a b g := by
  simp only [logInt,sub_div,intervalIntegral.integral_sub (r₀.int p) (r₀.int q)]

theorem mono (p : ContinuousOn f (Ioi 0)) (q : ContinuousOn g (Ioi 0))
    (z : ∀ h∈Icc a b,f h≤g h) : logInt a b f≤logInt a b g :=
  intervalIntegral.integral_mono_on r₀.ord (r₀.int p) (r₀.int q) fun h i =>
    div_le_div_of_nonneg_right (z h i) (le_of_lt (r₀.inc i))

theorem ct {E : Type*} [TopologicalSpace E] {S : Set E} {H : E → ℝ → ℝ}
    (p : ContinuousOn (Function.uncurry H) (S ×ˢ Ioi 0)) :
    ContinuousOn (fun z => logInt a b (H z)) S :=
  cint (H:=fun z x => H z x/x) r₀.ord
    ((p.mono (prod_mono (Subset.refl S) r₀.inc)).div continuousOn_snd
      fun _ i => ne_of_gt (r₀.inc i.2))

theorem swap (i : t≤s) (p : ContinuousOn (Function.uncurry H) (Icc t s ×ˢ Ioi 0)) :
    (∫ z in t..s,logInt a b (H z))=logInt a b (fun h => ∫ z in t..s,H z h) := by
  have h := rect_swap (H:=fun z x => H z x/x) i r₀.ord
    ((p.mono (prod_mono (Subset.refl _) r₀.inc)).div continuousOn_snd
      fun _ j => ne_of_gt (r₀.inc j.2))
  simpa only [logInt,intervalIntegral.integral_div] using h
end Band
end Cap

end

/-! ## Balance of capped increments on time and scale intervals -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

structure Strip (t s : ℝ) : Prop where
  left : 0≤t
  ord : t≤s
  right : s≤1

theorem Strip.inc (i : Strip t s) : Icc t s⊆unitSeg := Icc_subset_Icc i.left i.right
theorem Strip.start (i : Strip t s) : t∈unitSeg := ⟨i.left,i.ord.trans i.right⟩
theorem Strip.stop (i : Strip t s) : s∈unitSeg := ⟨i.left.trans i.ord,i.right⟩

def score (k d : ℝ) (n : ℝ → ℝ) (F G : ℝ → ℝ → ℝ) (s) :=
  value k d (n s) (F s) (G s)

def update (k d : ℝ) (n j : ℝ → ℝ) (F G U W : ℝ → ℝ → ℝ) (s) :=
  change k d (n s) (F s) (G s) (U s) (W s) (j s)

theorem first_ct {E : Type*} [TopologicalSpace E] {D : Set E} {H : E → ℝ → ℝ}
    (p : ContinuousOn (Function.uncurry H) (D ×ˢ Ioi 0)) (i : 0<h) :
    ContinuousOn (fun z => H z h) D :=
  p.comp (continuousOn_id.prodMk continuousOn_const) fun _ j => ⟨j,i⟩

namespace Run
variable (z₁ : Run n j F G U W)
include z₁

theorem scores (l : 0<k) (d) :
    ContinuousOn (Function.uncurry (score k d n F G)) (unitSeg ×ˢ Ioi 0) :=
  z₁.slab.val_ct (z₁.slab.loaded (lift z₁.cy)) l d

theorem updates (l : 0<k) (e : 0<d) :
    ContinuousOn (Function.uncurry (update k d n j F G U W)) (unitSeg ×ˢ Ioi 0) :=
  z₁.slab.change_ct (z₁.slab.loaded (lift z₁.cy))
    (z₁.slab.loaded (lift z₁.cu)) (z₁.slab.loaded (lift z₁.cw)) l e
    (z₁.cj.comp continuousOn_fst fun _ y => y.1)

theorem fixed_time (l : 0<k) (e : 0<d) (i : Strip t s) (v : 0<h) :
    (∫ z in t..s,update k d n j F G U W z h)=score k d n F G s h-score k d n F G t h := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=fun z => score k d n F G z h)
    i.ord ((first_ct (z₁.scores l d) v).mono i.inc) ?_
    (ContinuousOn.intervalIntegrable_of_Icc i.ord ((first_ct (z₁.updates l e) v).mono i.inc))
  intro z a
  exact z₁.val_time l e v ⟨i.left.trans_lt a.1,a.2.trans_le i.right⟩

theorem increment (l : 0<k) (e : 0<d) (i : Strip t s) (v : Band a b) :
    (∫ z in t..s,logInt a b (update k d n j F G U W z))=
      logInt a b (score k d n F G s)-logInt a b (score k d n F G t) := by
  rw [v.swap i.ord ((z₁.updates l e).mono (prod_mono i.inc (Subset.refl _))),
    ←v.sub (slice_ct (z₁.scores l d) i.stop) (slice_ct (z₁.scores l d) i.start)]
  exact v.cong fun _ w => z₁.fixed_time l e i w
end Run
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.rect_swap
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Band.swap
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Run.increment
