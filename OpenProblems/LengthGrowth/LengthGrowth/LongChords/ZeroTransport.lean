import LengthGrowth.LongChords.ZeroWindow

/-! # Cancellation of the uniform transport and the mass change -/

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

theorem bd (i : Periodic f) : f 1=f 0 := by simpa using i 0

theorem per_rate (p : Periodic f) (m h) : Periodic (rate m h f) := by
  intro x
  rw [rate,rate,show x+1+h=x+h+1 by ring,p _,p _]

theorem per_force (p : Periodic f) (q : Periodic g) (k d m h) :
    Periodic (force k d m f g h) := by
  intro x
  rw [force,force,per_rate p m h x,per_rate q m h x]

theorem per_edge (p : Periodic f) (q : Periodic g) (k d m h) :
    Periodic (edge k d m f g h) := by
  intro x
  rw [edge,edge,per_rate p m h x,per_rate q m h x]

theorem per_tip (p : Periodic f) (q : Periodic g) (k d m h) :
    Periodic (tip k d m f g h) := by
  intro x
  rw [tip,tip,per_force p q k d m h x,per_force q p k d m h x,
    show x+1+h=x+h+1 by ring,Balance.deriv_loop p _,Balance.deriv_loop q _]

theorem over_eq (h : ℝ) (f w) : over h f w=avg h f (w-h) := by
  rw [over,box,intervalIntegral.integral_comp_sub_left f,sub_zero,avg,sub_add_cancel]

theorem cover (p : Continuous f) (h) : Continuous (over h f) := by
  simp only [show over h f=fun w => avg h f (w-h) from funext (over_eq h f)]
  exact (avg_cont p _).comp (continuous_id'.sub continuous_const)

theorem over_total (i : 0<h) (p : Continuous f) (q : Periodic f) :
    total (over h f)=total f := by
  simp only [show over h f=fun w => avg h f (w-h) from funext (over_eq h f),sub_eq_add_neg]
  rw [total_shift (avg_per q h),total_avg i p q]

theorem over_parts (p : Continuous f) (r : Periodic f) (q : Loop g) (h) :
    pair f (secant h g)=pair (over h f) (deriv g) := by
  have e : Periodic (over h f) := by
    intro x
    rw [over_eq,over_eq,show x+1-h=x-h+1 by ring,avg_per r h _]
  have a (x) : HasDerivAt (over h f) (-Balance.adj h f x) x := by
    rw [show over h f=fun w => avg h f (w-h) from funext (over_eq h f)]
    apply ((avg_prime p (x-h) h).comp x ((hasDerivAt_id' x).sub_const h)).congr_deriv
    rw [mul_one,secant,sub_add_cancel,Balance.adj]
    ring
  rw [Equation.loop_parts (cover p h) q.ct (f₁:=fun x => -Balance.adj h f x)
    (Balance.adj_cont p h).neg q.cd a q.dx (by rw [bd e,bd q.per]),
    ←Balance.adj_pair p q.ct r q.per]
  simp only [pair,neg_mul,intervalIntegral.integral_neg,neg_neg]
end Cap

end

/-! ## Periodic transport against the moving chord -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

def push (k d m : ℝ) (f g : ℝ → ℝ) (h : ℝ) (V Z : ℝ → ℝ) (w) :=
  force k d m f g h w*secant h V w+force k d m g f h w*secant h Z w

def slide (L f : ℝ → ℝ) (x : ℝ) := L x*deriv f x
def slopeAt (k d m : ℝ) (f g : ℝ → ℝ) (h : ℝ) (x) :=
  force k d m f g h x*rate m h (deriv f) x+
  force k d m g f h x*rate m h (deriv g) x

theorem slide_eq (u : 0<m) (k d f g h L x) :
    push k d m f g h (slide L f) (slide L g) x =
      m*(slopeAt k d m f g h x*L x+tip k d m f g h x*secant h L x) := by
  unfold push slopeAt tip slide rate secant
  by_cases i : h=0
  · simp [i]
  field_simp
  ring

theorem drift_action (l : 0<k) (e : 0<d) (p : Loop f) (q : Loop g) (u : 0<m)
    (b : Loop L) (h) :
    total (push k d m f g h (slide L f) (slide L g))=
      m*(pair (over h (tip k d m f g h)) (deriv L)-pair (edge k d m f g h) (deriv L)) := by
  have t := ctip l e p q m h
  have a := cforce l e p.ct q.ct m h
  have c := cforce l e q.ct p.ct m h
  have v : Continuous (slopeAt k d m f g h) :=
    (a.mul (crate p.cd _ _)).add (c.mul (crate q.cd _ _))
  have y := Equation.loop_parts (cedge l p.ct q.ct d m h) b.ct v b.cd
    (edge_space l e p q m h) b.dx (by rw [bd (per_edge p.per q.per k d m h),bd b.per])
  rw [←over_parts t (per_tip p.per q.per k d m h) b h,y]
  rw [show push k d m f g h (slide L f) (slide L g)=
      fun x => m*(slopeAt k d m f g h x*L x+tip k d m f g h x*secant h L x)
      from funext (slide_eq u _ _ _ _ _ L),total_scale]
  rw [total_add (f:=fun x => slopeAt k d m f g h x*L x)
    (g:=fun x => tip k d m f g h x*secant h L x) (v.mul b.ct)
    (t.mul (secant_cont b.ct h)),sub_neg_eq_add,add_comm]
  rfl

theorem subtract_mean (i : Continuous f) (j : Continuous g) (u : 0<m)
    (w : ∀ x,L x=(g x-total g)/m) :
    m*pair f L=pair f g-total g*total f := by
  have r (x) : m*(f x*L x)=f x*g x-total g*f x := by
    rw [w];field_simp
  change m*total (fun x => f x*L x)=_
  rw [←total_scale,show (fun x => m*(f x*L x))=fun x => f x*g x-total g*f x from funext r,
    total_diff (f:=fun x => f x*g x) (g:=fun x => total g*f x)
      (i.mul j) (continuous_const.mul i),total_scale]
  rfl
end Cap

end

/-! ## The mean mass loss cancels the uniform transport -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

def book (k d m : ℝ) (f g L : ℝ → ℝ) (h) :=
  pair (correction k d m f g h) L-total L*total (edge k d m f g h)

def due (k d m : ℝ) (f g L : ℝ → ℝ) (h) :=
  pair (bill k d m f g h) L-total L*(total (tip k d m f g h)-total (tilt k d m f g h))


theorem cbill (l : 0<k) (e : 0<d) (p : Loop f) (q : Loop g) (u : 0<m) (i : 0<h) :
    Continuous (bill k d m f g h) :=
  continuousOn_univ.mp ((along p.ct u i).bill_ct (along q.ct u i) l e continuousOn_id
    (along p.cd u i) (along q.cd u i))

theorem cboth (l : 0<k) (e : 0<d) (p : Continuous f) (q : Continuous g) (u : 0<m) (i : 0<h) :
    Continuous (correction k d m f g h) ∧ Continuous (weight k d m f g h) := by
  obtain ⟨v,w⟩ := (along p u i).both (along q u i) l e continuousOn_id
  exact ⟨continuousOn_univ.mp v,continuousOn_univ.mp w⟩

theorem transport (l : 0<k) (e : 0<d) (p : Loop f) (q : Loop g) (u : 0<m) (i : 0<h)
    (b : Loop V) (j : Continuous L) (z : ∀ x,deriv V x=(L x-total L)/m) :
    (-total L)*(total (edge k d m f g h)-total (tilt k d m f g h))+
      total (push k d m f g h (slide V f) (slide V g))=
      due k d m f g L h-pair (weight k d m f g h) L := by
  have t := ctip l e p q m h
  have r := cedge l p.ct q.ct d m h
  have y := cover t h
  have a := (cboth l e p.ct q.ct u i).2
  have d₁ : pair (bill k d m f g h) L=
      pair (weight k d m f g h) L +pair (over h (tip k d m f g h)) L-
        pair (edge k d m f g h) L := by
    unfold bill pair
    simp only [sub_mul,add_mul]
    erw [intervalIntegral.integral_sub (((a.mul j).add (y.mul j)).intervalIntegrable ..)
      ((r.mul j).intervalIntegrable ..),intervalIntegral.integral_add
      ((a.mul j).intervalIntegrable ..) ((y.mul j).intervalIntegrable ..)]
    rfl
  rw [drift_action l e p q u b,mul_sub m,subtract_mean y j u z,
    subtract_mean r j u z,over_total i t (per_tip p.per q.per k d m h),due,d₁]
  ring
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.over_parts
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.over_total
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.drift_action
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.transport
