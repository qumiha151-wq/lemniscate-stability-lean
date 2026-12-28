import LengthGrowth.LongChords.ZeroScale

/-! # The chain rule with a varying mass -/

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

def massWork (k d m : ℝ) (f g : ℝ → ℝ) (h w : ℝ) :=
  edge k d m f g h w-tilt k d m f g h w

def value (k d m : ℝ) (f g : ℝ → ℝ) (h : ℝ) := m*total (edge k d m f g h)

def change (k d m : ℝ) (f g V Z : ℝ → ℝ) (β h : ℝ) :=
  β*(total (edge k d m f g h)-total (tilt k d m f g h))+total (push k d m f g h V Z)

theorem rate_time (u : 0<n s) (r : HasDerivAt n β s)
    (i : ∀ x,HasDerivAt (fun t => F t x) (V x) s) (h w) :
    HasDerivAt (fun t => rate (n t) h (F t) w)
      ((secant h V w-β*rate (n s) h (F s) w)/n s) s := by
  have v := (((i (w+h)).sub (i w)).div_const h).div r u.ne'
  rw [show (fun t => rate (n t) h (F t) w)=fun t => (F t (w+h)-F t w)/h/n t by
    funext;unfold rate;ring]
  apply v.congr_deriv
  unfold rate secant
  simp only [Pi.sub_apply]
  by_cases z : h=0
  · simp [z]
  field_simp

theorem density_time (l : 0<k) (e : 0<d) (u : 0<n s) (r : HasDerivAt n β s)
    (i : ∀ x,HasDerivAt (fun t => F t x) (V x) s)
    (j : ∀ x,HasDerivAt (fun t => G t x) (Z x) s) (h w) :
    HasDerivAt (fun t => n t*edge k d (n t) (F t) (G t) h w)
      (β*massWork k d (n s) (F s) (G s) h w + push k d (n s) (F s) (G s) h V Z w) s := by
  apply (r.mul (dphi l e (rate_time u r i h w) (rate_time u r j h w))).congr_deriv
  unfold massWork edge tilt push force
  field_simp
  ring

theorem cpush (l : 0<k) (e : 0<d) (p : Continuous f) (q : Continuous g)
    (v : Continuous V) (z : Continuous Z) (m h) :
    Continuous (push k d m f g h V Z) :=
  ((cforce l e p q m h).mul (secant_cont v h)).add
    ((cforce l e q p m h).mul (secant_cont z h))

theorem work_total (l : 0<k) (e : 0<d) (p : Continuous f) (q : Continuous g)
    (v : Continuous V) (z : Continuous Z) (m β h) :
    total (fun x => β*massWork k d m f g h x+push k d m f g h V Z x)=
      change k d m f g V Z β h := by
  have i := cedge l p q d m h
  have a := ctilt l e p q m h
  rw [total_add (f:=fun x => β*massWork k d m f g h x)
    (continuous_const.mul (i.sub a)) (cpush l e p q v z m h),total_scale]
  unfold massWork change
  rw [total_diff i a]
end Cap

end

/-! ## Continuity of the spatially integrated rate -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {E : Type*} [TopologicalSpace E] {D : Set E}
  {n j x₁ y₁ : E → ℝ} {F G : E → ℝ → ℝ}

variable {U W : E → ℝ → ℝ}
namespace Track

variable (a₁ : Track D n j F)
include a₁

theorem sec (i : ContinuousOn x₁ D) :
    ContinuousOn (fun z => secant (j z) (F z) (x₁ z)) D :=
  ((a₁.read (i.add a₁.step)).sub (a₁.read i)).div a₁.step fun z t => (a₁.hp z t).ne'

theorem loaded (v : ContinuousOn (Function.uncurry U) (D ×ˢ univ)) : Track D n j U :=
  ⟨a₁.mass,a₁.step,a₁.mp,a₁.hp,v⟩

variable (b₁ : Track D n j G)
include b₁
theorem val_ct (l : 0<k) (d) :
    ContinuousOn (fun z => value k d (n z) (F z) (G z) (j z)) D :=
  a₁.mass.mul (ctotal (F:=fun z => edge k d (n z) (F z) (G z) (j z))
    (a₁.longer.edge_ct b₁.longer l continuousOn_snd d))

variable (v₁ : Track D n j U) (v₂ : Track D n j W)
include v₁ v₂
theorem push_ct (l : 0<k) (e : 0<d) (i : ContinuousOn x₁ D) :
    ContinuousOn (fun z => push k d (n z) (F z) (G z) (j z) (U z) (W z) (x₁ z)) D :=
  ((a₁.force_ct b₁ l e i).mul (v₁.sec i)).add ((b₁.force_ct a₁ l e i).mul (v₂.sec i))

theorem move_ct (l : 0<k) (e : 0<d) (i : ContinuousOn x₁ D) (w : ContinuousOn y₁ D) :
    ContinuousOn (fun z => y₁ z*massWork k d (n z) (F z) (G z) (j z) (x₁ z)+
      push k d (n z) (F z) (G z) (j z) (U z) (W z) (x₁ z)) D :=
  (w.mul ((a₁.edge_ct b₁ l i d).sub (a₁.tilt_ct b₁ l e i))).add (a₁.push_ct b₁ v₁ v₂ l e i)

theorem change_ct (l : 0<k) (e : 0<d) (w : ContinuousOn y₁ D) :
    ContinuousOn (fun z => change k d (n z) (F z) (G z) (U z) (W z) (y₁ z) (j z)) D := by
  have s := a₁.longer
  have t := b₁.longer
  have r := v₁.longer
  have u := v₂.longer
  exact (w.mul ((ctotal (F:=fun z => edge k d (n z) (F z) (G z) (j z))
    (s.edge_ct t l continuousOn_snd d)).sub
    (ctotal (F:=fun z => tilt k d (n z) (F z) (G z) (j z))
      (s.tilt_ct t l e continuousOn_snd)))).add
    (ctotal (F:=fun z => push k d (n z) (F z) (G z) (j z) (U z) (W z))
      (s.push_ct t r u l e continuousOn_snd))
end Track
end Cap

end

/-! ## Exact time derivative at each fixed scale -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

structure Run (n j : ℝ → ℝ) (F G U W : ℝ → ℝ → ℝ) : Prop where
  cn : ContinuousOn n unitSeg
  pos : ∀ s∈unitSeg,0<n s
  cj : ContinuousOn j unitSeg
  cx : ContinuousOn (Function.uncurry F) (unitSeg ×ˢ univ)
  cy : ContinuousOn (Function.uncurry G) (unitSeg ×ˢ univ)
  cu : ContinuousOn (Function.uncurry U) (unitSeg ×ˢ univ)
  cw : ContinuousOn (Function.uncurry W) (unitSeg ×ˢ univ)
  dn : ∀ s∈Ioo (0:ℝ) 1,HasDerivAt n (j s) s
  dx : ∀ s∈Ioo (0:ℝ) 1,∀ x,HasDerivAt (fun t => F t x) (U s x) s
  dy : ∀ s∈Ioo (0:ℝ) 1,∀ x,HasDerivAt (fun t => G t x) (W s x) s

namespace Run
variable (z₁ : Run n j F G U W)
include z₁

theorem track (i : 0<h) : Track unitSeg n (fun _ => h) F :=
  ⟨z₁.cn,continuousOn_const,z₁.pos,fun _ _ => i,z₁.cx⟩

theorem slab : Track (unitSeg ×ˢ Ioi (0:ℝ)) (fun x => n x.1) (fun x => x.2) (fun x => F x.1) :=
  ⟨z₁.cn.comp continuousOn_fst fun _ b => b.1,continuousOn_snd,fun _ b => z₁.pos _ b.1,
    fun _ b => b.2,z₁.cx.comp (continuousOn_fst.fst.prodMk continuousOn_snd)
      fun _ c => ⟨c.1.1,trivial⟩⟩

omit z₁ in
theorem lift (v : ContinuousOn (Function.uncurry F) (unitSeg ×ˢ univ)) :
    ContinuousOn (Function.uncurry (fun z : ℝ × ℝ => F z.1)) ((unitSeg ×ˢ Ioi 0) ×ˢ univ) :=
  v.comp (continuousOn_fst.fst.prodMk continuousOn_snd) fun _ c => ⟨c.1.1,trivial⟩

theorem val_time (l : 0<k) (e : 0<d) (i : 0<h) (r : s∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => value k d (n t) (F t) (G t) h)
      (change k d (n s) (F s) (G s) (U s) (W s) (j s) h) s := by
  have a := (z₁.track i).longer
  have b := ((z₁.track i).loaded z₁.cy).longer
  have y := ((z₁.track i).loaded z₁.cu).longer
  have v := ((z₁.track i).loaded z₁.cw).longer
  have c := a.mass.mul (a.edge_ct b l continuousOn_snd d)
  have f := a.move_ct b y v l e continuousOn_snd (z₁.cj.comp continuousOn_fst fun _ t => t.1)
  have o : unitSeg∈𝓝 s := Icc_mem_nhds r.1 r.2
  have z := prod_mono (Ioo_subset_Icc_self (a:=(0:ℝ)) (b:=1)) (subset_univ unitSeg)
  have u := fixed (F:=fun t x => n t*edge k d (n t) (F t) (G t) h x)
    (G:=fun t x => j t*massWork k d (n t) (F t) (G t) h x+
      push k d (n t) (F t) (G t) h (U t) (W t) x) zero_le_one
    (isOpen_Ioo.mem_nhds r) (c.mono z) (f.mono z)
    (fun t w x _ => density_time l e (z₁.pos t (Ioo_subset_Icc_self w))
      (z₁.dn t w) (z₁.dx t w) (z₁.dy t w) _ _)
  have m := mem_of_mem_nhds o
  rw [←work_total l e (continuousOn_univ.mp (slice_ct z₁.cx m)) (continuousOn_univ.mp (slice_ct z₁.cy m))
      (continuousOn_univ.mp (slice_ct z₁.cu m)) (continuousOn_univ.mp (slice_ct z₁.cw m))]
  simp only [intervalIntegral.integral_const_mul] at u
  exact u
end Run
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.density_time
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Track.change_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Run.val_time
