import LengthGrowth.ActualFlow.ForwardRescaling

noncomputable section
open Set
open LengthGrowth.ActualFlow

namespace PenalizedMigration

/-- Pure normal material equation for the energy E + μL, with
E = (1/2)∫k² ds and the counterclockwise choice of unit normal. -/
def IsPenalized (X : ForwardImmersion) (μ : ℝ) : Prop :=
  ∀ t,0<t → ∀u,HasDerivAt (fun s=>X.position s u)
    (((-force (X.position t) u+μ*curvature (X.position t) u : ℝ):ℂ)*normal (X.position t) u) t

def Crosses (X : ForwardImmersion) : Prop :=
  ∃ t : ℝ,0<t ∧ (∀u,0<(X.position 0 u).im) ∧ ∀u,(X.position t u).im<0

theorem rescale_equation {X : ForwardImmersion} {μ r : ℝ} (h : IsPenalized X μ)
    (hr : 0<r) : IsPenalized (X.rescaled r 0 hr le_rfl) (μ/r^2) := by
  intro t ht u
  let s := 0+t/r^4
  have hs : 0<s := by dsimp [s]; positivity
  have time : HasDerivAt (fun z : ℝ=>0+z/r^4) (1/r^4) t :=
    ((hasDerivAt_id t).div_const _).const_add 0
  have d := ((h s hs u).scomp t time).const_smul r
  change HasDerivAt (fun z : ℝ=>r • X.position (0+z/r^4) u)
    (((-force (scalePosition r (X.position s)) u+(μ/r^2)*curvature (scalePosition r (X.position s)) u : ℝ):ℂ)*
      normal (scalePosition r (X.position s)) u) t
  apply d.congr_deriv
  rw [scalePosition_force hr,scalePosition_curvature hr,scalePosition_normal hr]
  simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_pow]
  have nz : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  field_simp [nz]

theorem rescale_crosses {X : ForwardImmersion} (h : Crosses X) {r : ℝ} (hr : 0<r) :
    Crosses (X.rescaled r 0 hr le_rfl) := by
  obtain ⟨t,ht,h0,h1⟩:=h
  refine ⟨t*r^4,mul_pos ht (pow_pos hr 4),?_,?_⟩
  · intro u
    simpa only [ForwardImmersion.rescaled_position,zero_div,zero_add,Complex.smul_im,smul_eq_mul]
      using mul_pos hr (h0 u)
  · intro u
    simpa only [ForwardImmersion.rescaled_position,mul_div_cancel_right₀ _ (pow_ne_zero 4 hr.ne'),
      zero_add,Complex.smul_im,smul_eq_mul] using mul_neg_of_pos_of_neg hr (h1 u)

/-- A single positive penalty with a crossing provides an actual solution at
each prescribed positive penalty by parabolic rescaling. -/
theorem every_positive_penalty {μ : ℝ} (hm : 0<μ) {X : ForwardImmersion}
    (flow : IsPenalized X μ) (cross : Crosses X) (rate : ℝ) (hp : 0<rate) :
    ∃Y : ForwardImmersion,IsPenalized Y rate ∧ Crosses Y := by
  let r:=Real.sqrt (μ/rate)
  have hr : 0<r := Real.sqrt_pos.2 (div_pos hm hp)
  have changeRate : μ/r^2=rate := by
    dsimp [r]
    rw [Real.sq_sqrt (div_pos hm hp).le]
    field_simp
  refine ⟨X.rescaled r 0 hr le_rfl,?_,rescale_crosses cross hr⟩
  simpa only [changeRate] using rescale_equation flow hr

/-- The finite-time continuity assumption needed to transfer a strict free-flow
example. The earlier image is fixed throughout the penalty family. -/
theorem transfer_free_example (family : ℝ → ForwardImmersion) {t gap : ℝ}
    (ht : 0<t) (hg : 0<gap)
    (early : ∀μ>0,∀u,0<((family μ).position 0 u).im)
    (freeLate : ∀u,((family 0).position t u).im ≤ -gap)
    (positiveFlows : ∀μ>0, IsPenalized (family μ) μ)
    (atZero : ∀ε>0,∃δ>0,∀μ∈Ioo (0:ℝ) δ,∀u,
        ‖(family μ).position t u-(family 0).position t u‖<ε)
    (rate : ℝ) (hp : 0<rate) :
    ∃Y : ForwardImmersion,IsPenalized Y rate ∧ Crosses Y := by
  obtain ⟨δ,hδ,moves⟩:=atZero gap hg
  have p : 0<δ/2 := half_pos hδ
  refine every_positive_penalty p (positiveFlows _ p) ⟨t,ht,early _ p,?_⟩ rate hp
  intro u
  have e:=moves (δ/2) ⟨p,half_lt_self hδ⟩ u
  have im := (le_abs_self _).trans (Complex.abs_im_le_norm ((family (δ/2)).position t u-(family 0).position t u))
  rw [Complex.sub_im] at im
  linarith [freeLate u]

end PenalizedMigration
#print axioms PenalizedMigration.transfer_free_example
