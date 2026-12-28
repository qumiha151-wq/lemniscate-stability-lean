import LengthGrowth.LongChords.ZeroLeibniz

/-! # Local loss from a crossing chord -/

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

def rate (m h : ℝ) (f : ℝ → ℝ) (w : ℝ) := (f (w+h)-f w)/(m*h)
def side (d m : ℝ) (f g : ℝ → ℝ) (w t : ℝ) :=
  size (d*t) ((f (w+t)-f w)/m) ((g (w+t)-g w)/m)
def back (d m : ℝ) (f g : ℝ → ℝ) (w t : ℝ) :=
  size (d*t) ((f w-f (w-t))/m) ((g w-g (w-t))/m)
def edge (k d m : ℝ) (f g : ℝ → ℝ) (h w : ℝ) :=
  phi k d (rate m h f w) (rate m h g w)
def force (k d m : ℝ) (f g : ℝ → ℝ) (h w : ℝ) :=
  grad k d (rate m h f w) (rate m h g w)
def face (k d m : ℝ) (f g : ℝ → ℝ) (h w : ℝ) :=
  plus k d (rate m h f w) (rate m h g w)
def over (h : ℝ) (f : ℝ → ℝ) (w) := box h (fun t => f (w-t))
def correction (k d m : ℝ) (f g : ℝ → ℝ) (h w : ℝ) :=
  over h (edge k d m f g h) w-refund k (side d m f g w) h-refund k (back d m f g w) h
def weight (k d m : ℝ) (f g : ℝ → ℝ) (h w : ℝ) :=
  levy k (side d m f g w) h + levy k (back d m f g w) h - over h (face k d m f g h) w

variable {w : ℝ}

theorem shrink (i : 0<h) (d a b) :
    size d a b/h=size (d/h) (a/h) (b/h) := by
  simp only [div_eq_inv_mul,scale_size (inv_nonneg.mpr i.le)]

theorem side_end (i : 0<h) (d m f g w) :
    side d m f g w h/h=size d (rate m h f w) (rate m h g w) := by
  rw [side,shrink i,mul_div_cancel_right₀ _ i.ne']
  unfold rate
  congr 1 <;> ring

theorem back_end (i : 0<h) (d m f g w) :
    back d m f g w h/h=size d (rate m h f (w-h)) (rate m h g (w-h)) := by
  rw [←side_end i,side,back,sub_add_cancel]

theorem split_face (l : 0<k) (i : 0<h) (d m f g w t) :
    face k d m f g h (w-t) ≤
      splitCost k (side d m f g w (h-t)/h)+splitCost k (back d m f g w t/h) := by
  rw [side,back,shrink i,shrink i]
  apply le_trans (le_of_eq ?_) (crossing l _ _ _ _ _ _)
  unfold face rate
  have j (p : ℝ → ℝ) :
      (p (w-t+h)-p (w-t))/(m*h)=
        (p (w+(h-t))-p w)/m/h+(p w-p (w-t))/m/h := by
    rw [show w-t+h=w+(h-t) by ring]
    ring
  rw [j f,j g,show d*(h-t)/h+d*t/h=d by field_simp;ring]
end Cap

end

/-! ## A nonnegative local loss and a bounded primitive -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ}

theorem csides (p : Continuous f) (q : Continuous g) (d m w) :
    Continuous (side d m f g w) ∧ Continuous (back d m f g w) := by
  unfold side back size
  constructor <;> fun_prop

theorem crate (p : Continuous f) (m h) : Continuous (rate m h f) :=
  ((p.comp (continuous_id'.add continuous_const)).sub p).div_const _

theorem cedge (l : 0<k) (p : Continuous f) (q : Continuous g) (d m h) :
    Continuous (edge k d m f g h) :=
  cphi l continuous_const (crate p _ _) (crate q _ _)

theorem cforce (l : 0<k) (e : 0<d) (p : Continuous f) (q : Continuous g) (m h) :
    Continuous (force k d m f g h) :=
  cgrad l e (crate p _ _) (crate q _ _)

theorem cface (l : 0<k) (e : 0<d) (p : Continuous f) (q : Continuous g) (m h) :
    Continuous (face k d m f g h) :=
  cplus l e (crate p _ _) (crate q _ _)

theorem correction_cap (l : 0<k) (i : 0<h) (p : Continuous f) (q : Continuous g) (d m w) :
    |correction k d m f g h w|≤3/k := by
  obtain ⟨a,b⟩ := csides p q d m w
  obtain ⟨j,v⟩ := refund_range l i a
  obtain ⟨s,t⟩ := refund_range l i b
  have z : over h (edge k d m f g h) w∈Icc 0 (1/k) :=
    box_range i ((cedge l p q d m h).comp (continuous_const.sub continuous_id'))
      fun _ _ => val_bounds l _
  unfold correction
  rw [show 3/k=3*(1/k) by ring,abs_le]
  constructor <;> linarith [z.1,z.2]

theorem weight_range (l : 0<k) (e : 0<d) (i : 0<h)
    (p : Continuous f) (q : Continuous g) (m w) :
    weight k d m f g h w∈Icc 0 (4/k) := by
  obtain ⟨a,b⟩ := csides p q d m w
  have j := levy_range l i a fun _ => size_nn ..
  have v := levy_range l i b fun _ => size_nn ..
  have r : Continuous (fun t => face k d m f g h (w-t)) :=
    (cface l e p q m h).comp (continuous_const.sub continuous_id')
  have z := box_range i r (B:=2/k) (a:=0) fun _ _ => plus_range l _ _ _
  unfold weight over
  constructor
  · apply sub_nonneg.mpr
    have s : Continuous (fun x => splitCost k (side d m f g w (h-x)/h)) :=
      ((cost_continuous l.le).comp (a.div_const h)).comp (continuous_const.sub continuous_id')
    have t : Continuous (fun x => splitCost k (back d m f g w x/h)) :=
      (cost_continuous l.le).comp (b.div_const h)
    unfold levy
    rw [←box_rev (fun t => splitCost k (side d m f g w t/h)) h,
      ←box_add s t]
    exact box_mono i r (s.add t) fun _ _ => split_face l i d m f g w _
  rw [show 4/k=2/k+2/k by ring]
  linarith [j.2,v.2,z.1]
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.split_face
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.side_end
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.weight_range
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.correction_cap
