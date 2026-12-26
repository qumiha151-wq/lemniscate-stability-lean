import SolitonClassification.NearMinimum.FourLimits

/-! # The unique common half-phase point and its two limiting times -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (endTime density waveHeight)

variable {j : ℕ → ℝ}

open Ray (left_pos left_center center_right right_end)

def window := Icc Ray.leftTime Ray.rightTime

theorem front_lt : Ray.leftTime<Ray.rightTime := left_center.trans center_right

theorem in_window (h : t∈window) : t∈Ioo 0 endTime :=
  ⟨left_pos.trans_le h.1,h.2.trans_lt right_end⟩

theorem in_window' (h : t∈window) : 2*Ray.center-t∈window := by
  have g : 2*Ray.center=Ray.leftTime+Ray.rightTime := by
    unfold Ray.center Ray.leftTime Ray.rightTime;ring
  rw [g]
  exact ⟨by linarith only [h.2],by linarith only [h.1]⟩

theorem mid_parameter (t : ℝ) : parameter (-1) (2*Ray.center-t)=parameter 1 t := by
  unfold parameter;rw [←center_eq];ring

theorem in_wave (h : s≤Ray.leftTime) (k : x≤Ray.leftTime) (m : t∈window) :
    parameter 1 t∈Icc (parameter 1 s) (parameter (-1) x) := by
  have a := mul_le_mul_of_nonneg_left (h.trans m.1) D_pos.le
  have b := mul_le_mul_of_nonneg_left (k.trans (in_window' m).1) D_pos.le
  simp only [parameter,one_mul,neg_one_mul,←center_eq]
  exact ⟨by linarith only [a],by linarith only [b]⟩

structure Increasing (p : Profile) (e σ s : ℝ) : Prop where
  before : s<Ray.leftTime
  positive : ∀ t∈window, 0<rate p e t
  deriv : ∀ t∈window, HasDerivAt (clockScaled p e σ s) (rate p e t) t

theorem Increasing.cont (h : Increasing p e σ s) : ContinuousOn (clockScaled p e σ s) window :=
  fun t i => (h.deriv t i).continuousAt.continuousWithinAt

theorem Increasing.strict (h : Increasing p e σ s) : StrictMonoOn (clockScaled p e σ s) window := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.cont
  intro x i
  rw [(h.deriv x (interior_subset i)).deriv]
  exact h.positive _ (interior_subset i)

theorem Selected.rising (d : Selected P Y W y i f v σ q u) :
    ∀ᶠ n in atTop, Increasing (P n) e σ (u n) := by
  have b := d.approach.eventually_lt_const left_pos
  have h : ∀ᶠ n in atTop, ∀ t∈window, 0<rate (P n) e t := by
    apply on_intervals tendsto_const_nhds tendsto_const_nhds
    intro φ l t j r m g
    have a := (d.sub l).uniform_rate right_end (_root_.half_pos (Ray.density_pos (in_window j)))
    have y := (Ray.density_cont.tendsto _).comp g
    filter_upwards [a,l.eventually b,y.eventually_const_lt
      (half_lt_self (Ray.density_pos (in_window j)))] with n w k v
    have q := w _ ⟨k.le.trans (m n).1,(m n).2⟩
    change _<density (r n) at v
    simp only [Function.comp_apply] at q
    linarith only [(abs_lt.mp q).1,v]
  obtain ⟨C,a,k⟩ := d.lower right_end
  filter_upwards [b,h,k] with n m c w
  exact ⟨m,c,fun _ j => slope i σ (fun x h => a.trans_le (w x h)) ⟨m.le.trans j.1,j.2⟩⟩

end Radial

end

/-! ## The two halves reach exactly the same phase at a common physical point -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (endTime density waveHeight)

variable {j : ℕ → ℝ}

open Ray (left_pos left_center center_right right_end)

def halfTarget (p : Profile) (s t : ℝ) :=
  (Wave.target (number p s t)/2)/(D*p.A)^2

structure Meeting (p : Profile) (s t σ τ x : ℝ) : Prop where
  label : Wave.Label p.slow (parameter 1 s) (parameter (-1) t) σ τ (number p s t)
  inside : x∈window
  first : Increasing p 1 σ s
  last : Increasing p (-1) τ t
  left : clockPhase p 1 σ s x=Wave.target (number p s t)/2
  right : clockPhase p (-1) τ t (2*Ray.center-x)=Wave.target (number p s t)/2

theorem Meeting.unique (h : Meeting p s t σ τ x) (k : Meeting p s t σ τ z) : x=z := by
  apply h.first.strict.injOn h.inside k.inside
  rw [clockScaled,clockScaled,h.left,k.left]

theorem meet (h : Wave.Label p.slow (parameter 1 s) (parameter (-1) t) σ τ (number p s t))
    (a : Increasing p 1 σ s) (b : Increasing p (-1) τ t)
    (l : clockScaled p 1 σ s Ray.leftTime<halfTarget p s t)
    (r : halfTarget p s t<clockScaled p 1 σ s Ray.rightTime) :
    ∃! x, Meeting p s t σ τ x := by
  obtain ⟨x,j,g⟩ := intermediate_value_Icc front_lt.le a.cont ⟨l.le,r.le⟩
  have f : clockPhase p 1 σ s x=Wave.target (number p s t)/2 :=
    (div_left_inj' (sq_pos_of_pos (mul_pos D_pos p.Ap)).ne').mp g
  have k := h.phase_sum (in_wave a.before.le b.before.le j)
  have v : Meeting p s t σ τ x := by
    refine ⟨h,j,a,b,f,?_⟩
    rw [clockPhase] at f ⊢
    rw [mid_parameter]
    linarith only [k,f]
  exact ⟨x,v,fun _ m => m.unique v⟩

namespace CutPair
variable (c : CutPair P Y W y f r v w σ τ q u j)
include c

theorem half :
    Tendsto (fun n => halfTarget (P n) (u n) (j n)) atTop (𝓝 massStar) := by
  have h := c.total.div_const 2
  rw [mul_div_cancel_left₀ _ two_ne_zero] at h
  exact h.congr fun _ => div_right_comm _ _ _

theorem meetings : ∀ᶠ n in atTop, ∃! x, Meeting (P n) (u n) (j n) σ τ x := by
  have g (s : ℝ) (h : s∈Ioo 0 endTime) :=
    c.left.at_time (r:=fun _ => s) ⟨h.1.le,h.2⟩ tendsto_const_nhds
      ((c.left.approach.eventually_lt_const h.1).mono fun _ j => j.le)
  have a : Ray.leftTime∈Ioo 0 endTime := ⟨left_pos,front_lt.trans right_end⟩
  have b : Ray.rightTime∈Ioo 0 endTime := ⟨left_pos.trans front_lt,right_end⟩
  have l : Ray.center∈Icc 0 endTime := ⟨cpos.le,cend.le⟩
  have p := Ray.mass_strict (Ioo_subset_Icc_self a) l left_center
  have q := Ray.mass_strict l (Ioo_subset_Icc_self b) center_right
  filter_upwards [c.label,c.left.rising,c.right.rising,
    (g _ a).eventually_lt c.half p,c.half.eventually_lt (g _ b) q] with n h i j k m
  exact meet h i j k m

end CutPair
end Radial

end

/-! ## Convergence of the half-phase point in the two outward coordinates -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (endTime density waveHeight)

variable {j : ℕ → ℝ}

open Ray (left_pos left_center center_right right_end)

namespace CutPair
variable (c : CutPair P Y W y f r v w σ τ q u j)
include c

theorem location (a : 0<ε) :
    ∀ᶠ n in atTop, ∀ x, Meeting (P n) (u n) (j n) σ τ x → dist x Ray.center<ε := by
  have h : ∀ᶠ n in atTop, ∀ x ∈ window,
      Meeting (P n) (u n) (j n) σ τ x → dist x Ray.center<ε := by
    apply on_intervals tendsto_const_nhds tendsto_const_nhds
    intro φ i t m y k l
    by_cases z : t=Ray.center
    · subst t
      exact (Metric.tendsto_nhds.mp l ε a).mono fun _ p _ => p
    have w := in_window m
    have v := (c.left.sub i).at_time ⟨w.1.le,w.2⟩ l (by
      filter_upwards [(c.left.sub i).approach.eventually_lt_const left_pos] with n b
      exact b.le.trans (k n).1)
    have p : Ray.mass t≠massStar :=
      fun g => z (Ray.mass_strict.injOn (Ioo_subset_Icc_self w) ⟨cpos.le,cend.le⟩ g)
    have b := (v.sub (c.half.comp i)).eventually_ne (sub_ne_zero.mpr p)
    filter_upwards [b] with n r e
    exact False.elim (r (sub_eq_zero.mpr (congrArg (fun x : ℝ => x/(D*(P (φ n)).A)^2) e.left)))
  exact h.mono fun _ k x m => k x m.inside m

theorem midpoint :
    ∃ x : ℕ → ℝ, Tendsto x atTop (𝓝 Ray.center) ∧
      Tendsto (fun n => 2*Ray.center-x n) atTop (𝓝 Ray.center) ∧
      ∀ᶠ n in atTop, Meeting (P n) (u n) (j n) σ τ (x n) := by
  classical
  let x := fun n => if h : ∃ t, Meeting (P n) (u n) (j n) σ τ t then h.choose else 0
  have a : ∀ᶠ n in atTop, Meeting (P n) (u n) (j n) σ τ (x n) := by
    filter_upwards [c.meetings] with n k
    rw [show x n=k.exists.choose by exact dif_pos k.exists]
    exact k.exists.choose_spec
  have g : Tendsto x atTop (𝓝 Ray.center) := by
    rw [Metric.tendsto_nhds]
    intro ε p
    filter_upwards [a,c.location p] with n k h
    exact h _ k
  refine ⟨x,g,?_,a⟩
  have b := g.const_sub (2*Ray.center)
  rwa [show 2*Ray.center-Ray.center=Ray.center by ring] at b

end CutPair
end Radial

end

/-! ## Global uniqueness of the simultaneous half-phase point on the wave -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (endTime density waveHeight)

variable {j : ℕ → ℝ}

open Ray (left_pos left_center center_right right_end)

theorem Selected.earlier (d : Selected P Y W y i f v σ q u)
    (l : Tendsto j atTop (𝓝 massStar)) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (u n) Ray.leftTime,
      clockScaled (P n) e σ (u n) t<j n := by
  apply on_intervals d.approach tendsto_const_nhds
  intro φ k t m r g b
  have h : t∈Ico 0 endTime := ⟨m.1,m.2.trans_lt (front_lt.trans right_end)⟩
  have a := (d.sub k).at_time h b (Eventually.of_forall fun n => (g n).1)
  exact a.eventually_lt (l.comp k)
    (Ray.mass_strict ⟨m.1,h.2.le⟩ ⟨cpos.le,cend.le⟩ (m.2.trans_lt left_center))

def Shared (p : Profile) (s t σ τ x : ℝ) :=
  s≤x ∧ t≤2*Ray.center-x ∧
    clockPhase p 1 σ s x=Wave.target (number p s t)/2 ∧
    clockPhase p (-1) τ t (2*Ray.center-x)=Wave.target (number p s t)/2

theorem Meeting.shared (h : Meeting p s t σ τ x) : Shared p s t σ τ x :=
  ⟨h.first.before.le.trans h.inside.1,h.last.before.le.trans (in_window' h.inside).1,
    h.left,h.right⟩

namespace CutPair
variable (c : CutPair P Y W y f r v w σ τ q u j)
include c

theorem global_midpoint :
    ∀ᶠ n in atTop, ∃! x, Shared (P n) (u n) (j n) σ τ x := by
  filter_upwards [c.meetings,c.left.earlier c.half,c.right.earlier c.half] with n h a b
  obtain ⟨x,g,k⟩ := h
  refine ⟨x,g.shared,?_⟩
  rintro t ⟨p,q,l,r⟩
  have u : Ray.leftTime<t := by
    by_contra! m
    have d := a _ ⟨p,m⟩
    rw [clockScaled,l] at d
    exact lt_irrefl _ d
  have v : Ray.leftTime<2*Ray.center-t := by
    by_contra! m
    have d := b _ ⟨q,m⟩
    rw [clockScaled,r] at d
    exact lt_irrefl _ d
  have i : 2*Ray.center=Ray.leftTime+Ray.rightTime := by
    unfold Ray.center Ray.leftTime Ray.rightTime;ring
  exact k t ⟨g.label,⟨u.le,by linarith only [v,i]⟩,g.first,g.last,l,r⟩

end CutPair
end Radial

end

/-! ## The half-phase times in the actual section scales -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (endTime density waveHeight)

variable {j : ℕ → ℝ}

open Ray (left_pos left_center center_right right_end)

def relative (p : Profile) (x e s t : ℝ) :=
  (run p x e t-run p x e s)/run p x e s

theorem Selected.relative_limit (d : Selected P Y W y i f v σ q u)
    (l : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun n => relative (P n) (y n) e (u n) (r n)) atTop (𝓝 t) := by
  have h := (l.sub d.approach).div d.factor one_ne_zero
  rw [sub_zero,div_one] at h
  refine h.congr fun n => ?_
  rw [Pi.div_apply,relative,run_diff _ i,div_div_eq_mul_div,mul_comm]

namespace CutPair
variable (c : CutPair P Y W y f r v w σ τ q u j)
include c

theorem meeting_scales :
    ∃ x : ℕ → ℝ, (∀ᶠ n in atTop, Meeting (P n) (u n) (j n) σ τ (x n)) ∧
      Tendsto (fun n => relative (P n) (y n) 1 (u n) (x n)) atTop (𝓝 Ray.center) ∧
      Tendsto (fun n => relative (P n) (y n) (-1) (j n) (2*Ray.center-x n))
        atTop (𝓝 Ray.center) := by
  obtain ⟨x,l,r,h⟩ := c.midpoint
  exact ⟨x,h,c.left.relative_limit l,c.right.relative_limit r⟩

end CutPair
end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Increasing.strict
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.rising
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Meeting.unique
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.CutPair.meetings
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.CutPair.midpoint
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.CutPair.global_midpoint
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.CutPair.meeting_scales
