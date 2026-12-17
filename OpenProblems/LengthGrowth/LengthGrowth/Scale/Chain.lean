import LengthGrowth.Scale.Differential

/-! Differentiating at small energy and across the threshold. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Data.Step
variable {r s : ℝ → Data V} {t k : Data V} {x : ℝ}
  (h : Step r t x) (i : Step s k x)
include h

variable (l : 1/2 < ‖(r x).B‖)
  (z : ∀ᶠ y in 𝓝 x, (r y).σ = ‖(r y).Z‖^2)
include l z

theorem sigma : HasDerivAt (fun y => (r y).σ) (2*⟪(r x).Z,(r x).dz t⟫) x :=
  (h.z l).norm_sq.congr_of_eventuallyEq z

theorem bs : HasDerivAt (fun y => (r y).b) ((r x).db t) x := by
  have j := (dsχ _).comp x (h.sigma l z)
  apply j.congr_deriv
  unfold db
  ring

theorem gs : HasDerivAt (fun y => (r y).g) ((r x).dg t) x := by
  apply ((h.bs l z).mul (h.sigma l z)).congr_deriv
  unfold dg
  ring

theorem cs : HasDerivAt (fun y => (r y).c) ((r x).dc t) x := by
  have j := (dχ _).comp x (h.sigma l z)
  apply (j.add (h.gs l z)).congr_deriv
  unfold dc Data.b
  ring

theorem hs : HasDerivAt (fun y => (r y).H) ((r x).dH t) x := by
  apply ((h.gs l z).smul (h.z l)).congr_deriv
  exact add_comm ..

include i

omit z in
theorem pair : HasDerivAt (fun y => (r y).pair (s y)) ((r x).dpair (s x) t k) x := by
  apply ((h.u.clm_apply (h.z l)).inner ℝ (h.dz i l)).congr_deriv
  exact add_comm ..

theorem corr :
    HasDerivAt (fun y => (r y).correction (s y)) ((r x).dcorr (s x) t k) x := by
  apply ((h.bs l z).mul (h.pair i l)).congr_deriv
  unfold dcorr Data.pair
  ring

theorem density_active :
    HasDerivAt (fun y => (r y).I (s y)) ((r x).di (s x) t k) x := by
  apply ((((h.cs l z).mul h.a).sub ((h.hs l z).inner ℝ h.b)).add
    (h.corr i l z)).congr_deriv
  unfold di
  ring

theorem flux_active {P : ℝ → ℝ} {Q : ℝ → V} {D : ℝ}
    (u : HasDerivAt P ((s x).A+D) x) (v : HasDerivAt Q (s x).B x) :
    HasDerivAt (fun y => (r y).Φ (s y) (P y) (Q y))
      ((r x).dΦ t (s x) k (P x) (Q x) D) x := by
  apply ((((h.cs l z).mul u).sub ((h.hs l z).inner ℝ v)).add
    (h.corr i l z)).congr_deriv
  unfold dΦ
  ring

end Data.Step

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Data
variable (q s t k : Data V)

def Ready : Prop := q.A ≤ quiet → 1/2 < ‖q.B‖ ∧ q.σ = ‖q.Z‖^2

theorem far (a : quiet/2 < q.A) : 2*width < q.σ := by
  apply lt_of_lt_of_le _ (le_max_right ..)
  unfold quiet at a
  unfold width quiet
  nlinarith

theorem off_I (a : quiet/2 < q.A) : q.I s = 0 := by
  obtain ⟨u,_,v,w,_⟩ := q.off s (q.far a)
  simp only [I,correction,u,v,w,zero_mul,inner_zero_left,sub_zero,add_zero]

theorem off_flux (a : quiet/2 < q.A) (P : ℝ) (Q : V) : q.Φ t P Q = 0 := by
  obtain ⟨u,_,v,w,_⟩ := q.off t (q.far a)
  simp only [Φ,correction,u,v,w,zero_mul,inner_zero_left,sub_zero,add_zero]

theorem off_di (a : quiet/2 < q.A) : q.di s t k = 0 := by
  obtain ⟨u,_,v,w,l,_,e,f⟩ := q.off t (q.far a)
  simp [di,dcorr,u,v,w,l,e,f]

theorem off_df (a : quiet/2 < q.A) (P : ℝ) (Q : V) (D : ℝ) :
    q.dΦ s t k P Q D = 0 := by
  obtain ⟨u,_,v,w,l,_,e,f⟩ := q.off s (q.far a)
  simp [dΦ,dcorr,u,v,w,l,e,f]

theorem on_I (a : q.σ < width) : q.I s = q.A := by
  obtain ⟨u,_,v,w,_⟩ := q.quiet_zone s a
  simp [I,correction,u,v,w]

theorem on_charge (a : q.σ < width) (P : ℝ) (Q : V) (D : ℝ) :
    q.charge s t P Q D = D := by
  obtain ⟨u,_,v,_,l,_,e,f⟩ := q.quiet_zone s a
  obtain ⟨_,_,_,_,r,_,y,z⟩ := q.quiet_zone t a
  simp [charge,twist,u,v,l,e,f,r,y,z]

namespace Step
variable {r s : ℝ → Data V} {t k : Data V} {x : ℝ}
  (h : Step r t x) (i : Step s k x) (g : ∀ᶠ y in 𝓝 x, (r y).Ready)
include h g

theorem live (a : (r x).A < quiet) :
    1/2 < ‖(r x).B‖ ∧ ∀ᶠ y in 𝓝 x, (r y).σ = ‖(r y).Z‖^2 := by
  refine ⟨(g.self_of_nhds a.le).1,?_⟩
  filter_upwards [g,h.a.continuousAt.eventually_lt continuousAt_const a] with y j l
  exact (j l.le).2

include i
theorem density :
    HasDerivAt (fun y => (r y).I (s y)) ((r x).di (s x) t k) x := by
  rcases lt_or_ge (r x).A quiet with p|p
  · obtain ⟨l,z⟩ := h.live g p
    exact h.density_active i l z
  have a := lt_of_lt_of_le (half_lt_self quiet_pos) p
  rw [off_di _ _ _ _ a]
  apply (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [continuousAt_const.eventually_lt h.a.continuousAt a] with y hy
  exact off_I _ _ hy

theorem flux {P : ℝ → ℝ} {Q : ℝ → V} {D : ℝ}
    (u : HasDerivAt P ((s x).A+D) x) (v : HasDerivAt Q (s x).B x) :
    HasDerivAt (fun y => (r y).Φ (s y) (P y) (Q y))
      ((r x).dΦ t (s x) k (P x) (Q x) D) x := by
  rcases lt_or_ge (r x).A quiet with p|p
  · obtain ⟨l,z⟩ := h.live g p
    exact h.flux_active i l z u v
  have a := lt_of_lt_of_le (half_lt_self quiet_pos) p
  rw [off_df _ _ _ _ a]
  apply (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [continuousAt_const.eventually_lt h.a.continuousAt a] with y hy
  exact off_flux _ _ hy _ _

end Step
end Data

namespace Curve
variable [CompleteSpace V] {p : Arc V} {L : ℝ} (h : Curve p L)
include h

theorem ready (x : ℝ) : (p.read x).Ready := fun a =>
  ⟨h.Bfloor a,max_eq_left (pow_le_pow_left₀ (p.A_nn x) (h.Z_floor a) 2)⟩

theorem tiny_load {x : ℝ} (a : (p.read x).A ≤ tiny) : (p.read x).σ < width := by
  rw [((h.ready x) (a.trans tiny_le)).2]
  apply lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _)
    (h.Z_sqrt (a.trans tiny_le)) 2)
  rw [mul_pow,sq_sqrt (p.A_nn x)]
  unfold tiny at a
  linarith only [a,width_pos]

end Curve

end

end LengthGrowth.Scale
