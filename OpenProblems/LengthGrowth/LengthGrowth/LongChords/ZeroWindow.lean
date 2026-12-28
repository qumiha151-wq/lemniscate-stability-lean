import LengthGrowth.LongChords.ZeroSplit

/-! # Derivatives and continuity of the bounded scale correction -/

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

structure Loop (f : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ f
  cd : Continuous (deriv f)
  per : Periodic f

theorem Loop.ct (p : Loop f) : Continuous f := p.diff.continuous
theorem Loop.dx (p : Loop f) (x) : HasDerivAt f (deriv f x) x :=
  (p.diff x).hasDerivAt

def tilt (k d m : ℝ) (f g : ℝ → ℝ) (h w : ℝ) :=
  force k d m f g h w*rate m h f w+force k d m g f h w*rate m h g w
def tip (k d m : ℝ) (f g : ℝ → ℝ) (h w : ℝ) :=
  force k d m f g h w*(deriv f (w+h)/m)+force k d m g f h w*(deriv g (w+h)/m)
def bill (k d m : ℝ) (f g : ℝ → ℝ) (h w : ℝ) :=
  weight k d m f g h w+over h (tip k d m f g h) w-edge k d m f g h w

theorem face_eq (k d m f g h w) : face k d m f g h w=edge k d m f g h w+tilt k d m f g h w :=
  rfl

theorem rate_scale (p : Loop f) (i : 0<h) (m w) :
    HasDerivAt (fun t => rate m t f w) ((deriv f (w+h)/m-rate m h f w)/h) h := by
  have j := ((p.dx (w+h)).comp h ((hasDerivAt_id' h).const_add w)).sub_const (f w)
  have c := (j.div_const m).div (hasDerivAt_id' h) i.ne'
  rw [show (fun s => rate m s f w)=fun s => (f (w+s)-f w)/m/s by funext;unfold rate;ring]
  apply c.congr_deriv
  simp only [Function.comp_apply,rate]
  rw [show (f (w+h)-f w)/(m*h)=(f (w+h)-f w)/m/h by ring]
  field_simp

theorem edge_scale (l : 0<k) (e : 0<d) (i : 0<h) (p : Loop f) (q : Loop g) (m w) :
    HasDerivAt (fun t => edge k d m f g t w)
      ((edge k d m f g h w-(face k d m f g h w-tip k d m f g h w))/h) h := by
  apply (dphi l e (rate_scale p i m w) (rate_scale q i m w)).congr_deriv
  rw [face_eq]
  unfold tip tilt force
  ring

theorem rate_space (p : Loop f) (m h w) :
    HasDerivAt (rate m h f) (rate m h (deriv f) w) w := by
  have a := ((p.dx (w+h)).comp w ((hasDerivAt_id' w).add_const h)).sub (p.dx w)
  simpa only [mul_one] using! a.div_const (m*h)

theorem edge_space (l : 0<k) (e : 0<d) (p : Loop f) (q : Loop g) (m h w) :
    HasDerivAt (edge k d m f g h)
      (force k d m f g h w*rate m h (deriv f) w+
        force k d m g f h w*rate m h (deriv g) w) w :=
  dphi l e (rate_space p _ _ _) (rate_space q _ _ _)
end Cap

end

/-! ## Continuity of chords for a varying mass, scale and position -/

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

theorem phi_on (l : 0<k) (d : ℝ) (i : ContinuousOn x₁ D) (u : ContinuousOn y₁ D) :
    ContinuousOn (fun x => phi k d (x₁ x) (y₁ x)) D := by
  rw [continuousOn_iff_continuous_domRestrict] at *
  exact cphi l continuous_const i u

theorem grad_on (l : 0<k) (e : 0<d) (i : ContinuousOn x₁ D) (u : ContinuousOn y₁ D) :
    ContinuousOn (fun x => grad k d (x₁ x) (y₁ x)) D := by
  rw [continuousOn_iff_continuous_domRestrict] at *
  exact cgrad l e i u

structure Track (D : Set E) (n j : E → ℝ) (F : E → ℝ → ℝ) : Prop where
  mass : ContinuousOn n D
  step : ContinuousOn j D
  mp : ∀ z∈D,0<n z
  hp : ∀ z∈D,0<j z
  joint : ContinuousOn (Function.uncurry F) (D ×ˢ univ)

namespace Track
variable (a₁ : Track D n j F)
include a₁

theorem read (i : ContinuousOn x₁ D) :
    ContinuousOn (fun z => F z (x₁ z)) D :=
  a₁.joint.comp (continuousOn_id.prodMk i) fun _ s => ⟨s,trivial⟩

theorem longer : Track (D ×ˢ (univ : Set ℝ)) (fun z => n z.1) (fun z => j z.1)
    (fun z => F z.1) :=
  ⟨a₁.mass.comp continuousOn_fst fun _ t => t.1,
    a₁.step.comp continuousOn_fst fun _ t => t.1,
    fun _ t => a₁.mp _ t.1,fun _ t => a₁.hp _ t.1,
    a₁.joint.comp (continuousOn_fst.fst.prodMk continuousOn_snd) fun _ s => ⟨s.1.1,trivial⟩⟩

theorem quot (i : ContinuousOn x₁ D) :
    ContinuousOn (fun z => rate (n z) (j z) (F z) (x₁ z)) D :=
  ((a₁.read (i.add a₁.step)).sub (a₁.read i)).div (a₁.mass.mul a₁.step)
    fun z t => (mul_pos (a₁.mp z t) (a₁.hp z t)).ne'

variable (b₁ : Track D n j G)
include b₁
theorem edge_ct (l : 0<k) (i : ContinuousOn x₁ D) (d) :
    ContinuousOn (fun z => edge k d (n z) (F z) (G z) (j z) (x₁ z)) D :=
  phi_on l d (a₁.quot i) (b₁.quot i)

theorem force_ct (l : 0<k) (e : 0<d) (i : ContinuousOn x₁ D) :
    ContinuousOn (fun z => force k d (n z) (F z) (G z) (j z) (x₁ z)) D :=
  grad_on l e (a₁.quot i) (b₁.quot i)

theorem tilt_ct (l : 0<k) (e : 0<d) (i : ContinuousOn x₁ D) :
    ContinuousOn (fun z => tilt k d (n z) (F z) (G z) (j z) (x₁ z)) D :=
  ((a₁.force_ct b₁ l e i).mul (a₁.quot i)).add
    ((b₁.force_ct a₁ l e i).mul (b₁.quot i))

theorem face_ct (l : 0<k) (e : 0<d) (i : ContinuousOn x₁ D) :
    ContinuousOn (fun z => face k d (n z) (F z) (G z) (j z) (x₁ z)) D :=
  (a₁.edge_ct b₁ l i d).add (a₁.tilt_ct b₁ l e i)

theorem tip_ct (l : 0<k) (e : 0<d) (i : ContinuousOn x₁ D)
    (u : Track D n j (fun z => deriv (F z))) (v : Track D n j (fun z => deriv (G z))) :
    ContinuousOn (fun z => tip k d (n z) (F z) (G z) (j z) (x₁ z)) D :=
  ((a₁.force_ct b₁ l e i).mul ((u.read (i.add u.step)).div a₁.mass
    (fun z t => (a₁.mp z t).ne'))).add
    ((b₁.force_ct a₁ l e i).mul ((v.read (i.add v.step)).div a₁.mass
      (fun z t => (a₁.mp z t).ne')))
end Track
end Cap

end

/-! ## Continuity of the charge and its antiderivative -/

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

theorem over_ct (p : ContinuousOn j D) (b : ∀ z∈D,0<j z) (i : ContinuousOn x₁ D)
    (q : ContinuousOn (Function.uncurry F) (D ×ˢ univ)) :
    ContinuousOn (fun z => over (j z) (F z) (x₁ z)) D := by
  have w : ContinuousOn (fun z : E × ℝ => x₁ z.1-z.2) (D ×ˢ univ) :=
    (i.comp continuousOn_fst fun _ t => t.1).sub continuousOn_snd
  exact box_ct (H:=fun z t => F z (x₁ z-t))
    (q.comp (continuousOn_fst.prodMk w) fun _ t => ⟨t.1,trivial⟩) p fun z t => (b z t).ne'

namespace Track
variable (a₁ : Track D n j F) (b₁ : Track D n j G)
include a₁ b₁

theorem both (l : 0<k) (e : 0<d) (i : ContinuousOn x₁ D) :
    ContinuousOn (fun z => correction k d (n z) (F z) (G z) (j z) (x₁ z)) D ∧
    ContinuousOn (fun z => weight k d (n z) (F z) (G z) (j z) (x₁ z)) D := by
  have r : ContinuousOn (fun z : E × ℝ => x₁ z.1) (D ×ˢ univ) :=
    i.comp continuousOn_fst fun _ t => t.1
  have v := r.add continuousOn_snd
  have u := r.sub continuousOn_snd
  have y : ContinuousOn (fun z : E × ℝ => d*z.2) (D ×ˢ univ) :=
    continuousOn_const.mul continuousOn_snd
  have a : ContinuousOn (Function.uncurry (fun z => side d (n z) (F z) (G z) (x₁ z)))
      (D ×ˢ univ) := by
    have f := ((a₁.longer.read v).sub (a₁.longer.read r)).div a₁.longer.mass
      (fun z t => (a₁.longer.mp z t).ne')
    have g := ((b₁.longer.read v).sub (b₁.longer.read r)).div a₁.longer.mass
      (fun z t => (a₁.longer.mp z t).ne')
    exact (((f.pow 2).add (g.pow 2)).add (y.pow 2)).sqrt
  have b : ContinuousOn (Function.uncurry (fun z => back d (n z) (F z) (G z) (x₁ z)))
      (D ×ˢ univ) := by
    have f := ((a₁.longer.read r).sub (a₁.longer.read u)).div a₁.longer.mass
      (fun z t => (a₁.longer.mp z t).ne')
    have g := ((b₁.longer.read r).sub (b₁.longer.read u)).div a₁.longer.mass
      (fun z t => (a₁.longer.mp z t).ne')
    exact (((f.pow 2).add (g.pow 2)).add (y.pow 2)).sqrt
  have f := cost_ct l a a₁.step (fun z t => (a₁.hp z t).ne')
  have g := cost_ct l b a₁.step (fun z t => (a₁.hp z t).ne')
  have m := over_ct (F:=fun z => edge k d (n z) (F z) (G z) (j z)) a₁.step a₁.hp i
    (a₁.longer.edge_ct b₁.longer l continuousOn_snd d)
  have h := over_ct (F:=fun z => face k d (n z) (F z) (G z) (j z)) a₁.step a₁.hp i
    (a₁.longer.face_ct b₁.longer l e continuousOn_snd)
  exact ⟨(m.sub f.1).sub g.1,(f.2.add g.2).sub h⟩

theorem bill_ct (l : 0<k) (e : 0<d) (i : ContinuousOn x₁ D)
    (u : Track D n j (fun z => deriv (F z))) (v : Track D n j (fun z => deriv (G z))) :
    ContinuousOn (fun z => bill k d (n z) (F z) (G z) (j z) (x₁ z)) D :=
  (((a₁.both b₁ l e i).2).add
    (over_ct (F:=fun z => tip k d (n z) (F z) (G z) (j z)) a₁.step a₁.hp i
      (a₁.longer.tip_ct b₁.longer l e continuousOn_snd u.longer v.longer))).sub
      (a₁.edge_ct b₁ l i d)
end Track
end Cap

end

/-! ## Scale derivative of the exact bounded correction -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

theorem static (p : Continuous f) (u : 0<m) :
    Track (Ioi (0:ℝ)) (fun _ => m) (fun x => x) (fun _ => f) :=
  ⟨continuousOn_const,continuousOn_id,fun _ _ => u,fun _ i => i,(p.comp continuous_snd).continuousOn⟩

theorem along (p : Continuous f) (u : 0<m) (i : 0<h) :
    Track (univ : Set ℝ) (fun _ => m) (fun _ => h) (fun _ => f) :=
  ⟨continuousOn_const,continuousOn_const,fun _ _ => u,fun _ _ => i,
    (p.comp continuous_snd).continuousOn⟩

theorem ctip (l : 0<k) (e : 0<d) (p : Loop f) (q : Loop g) (m h) :
    Continuous (tip k d m f g h) :=
  ((cforce l e p.ct q.ct m h).mul ((p.cd.comp
    (continuous_id'.add continuous_const)).div_const m)).add
    ((cforce l e q.ct p.ct m h).mul ((q.cd.comp
      (continuous_id'.add continuous_const)).div_const m))

theorem dcorrection (l : 0<k) (e : 0<d) (p : Loop f) (q : Loop g)
    (u : 0<m) (i : 0<h) (w) :
    HasDerivAt (fun s => correction k d m f g s w) (bill k d m f g h w/h) h := by
  have a := (static p.ct u).longer
  have b := (static q.ct u).longer
  have y : ContinuousOn (fun z : ℝ × ℝ => w-z.2) (Ioi (0:ℝ) ×ˢ univ) :=
    continuousOn_const.sub continuousOn_snd
  have t := a.tip_ct b l e y (static p.cd u).longer (static q.cd u).longer
  have z := dbox (F:=fun h r => edge k d m f g h (w-r))
    (G:=fun h r => face k d m f g h (w-r)-tip k d m f g h (w-r))
    i (a.edge_ct b l y d) ((a.face_ct b l e y).sub t)
    (fun _ v _ _ => edge_scale l e v p q m _)
  obtain ⟨v₁,v₂⟩ := csides p.ct q.ct d m w
  have d₁ := drefund l i v₁ (fun _ => size_nn ..)
  have d₂ := drefund l i v₂ (fun _ => size_nn ..)
  apply ((z.sub d₁).sub d₂).congr_deriv
  have c : Continuous (fun r => face k d m f g h (w-r)) :=
    (cface l e p.ct q.ct m h).comp (continuous_const.sub continuous_id')
  have j : Continuous (fun r => tip k d m f g h (w-r)) :=
    (ctip l e p q m h).comp (continuous_const.sub continuous_id')
  rw [box_sub c j,side_end i,back_end i]
  unfold bill weight over edge phi
  ring
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.edge_scale
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.edge_space
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Track.quot
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Track.tip_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Track.both
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Track.bill_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.dcorrection
