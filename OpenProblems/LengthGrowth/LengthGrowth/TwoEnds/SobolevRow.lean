import LengthGrowth.TwoEnds.IntrinsicOperator

/-! # One absolutely continuous derivative pair across the center -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

def Linked (f g : H) : Prop := rep f g =ᵐ[half] ⇑f

def LineRow (f g : Whole) : Prop :=
  ∃ F : ℝ → ℂ, Continuous F ∧ F =ᵐ[volume] ⇑f ∧
    ∀ s t, F t - F s = ∫ r in s..t, g r

def WholeH2 (u : LineLow) : Prop := ∀ i : Fin 2, LineRow (u i.castSucc) (u i.succ)

theorem Linked.add {p q f g : H} (a : Linked p q) (b : Linked f g) : Linked (p+f) (q+g) := by
  unfold Linked at *
  filter_upwards [half_pos,a,b,Lp.coeFn_add p f] with s hs u v w
  rw [rep_add _ _ _ _ s hs.le,u,v,w]
  rfl

theorem Linked.sub {p q f g : H} (a : Linked p q) (b : Linked f g) : Linked (p-f) (q-g) := by
  have e : Linked ((-1:ℂ) • f) ((-1:ℂ) • g) := by
    unfold Linked at *
    filter_upwards [half_pos,b,Lp.coeFn_smul (-1:ℂ) f] with s hs u v
    rw [rep_smul _ _ _ s hs.le,u,v]
    rfl
  simpa only [neg_one_smul,sub_eq_add_neg] using a.add e

theorem glue_row (i : Fin 4) (u : Linked (x i.castSucc) (x i.succ))
    (v : Linked (y i.castSucc) (y i.succ))
    (b : boundary x i = (-1:ℂ)^i.val * boundary y i) :
    LineRow (unite x y i.castSucc) (unite x y i.succ) := by
  unfold Linked at u v
  let F (s : ℝ) := boundary x i + ∫ r in (0:ℝ)..s, lineField x y i.succ r
  have h := lineField_integrable x y i.succ
  refine ⟨F,continuous_const.add (intervalIntegral.continuous_primitive h 0),
    EventuallyEq.trans (both_sides ?_ ?_) (unite_ae x y i.castSucc).symm,?_⟩
  · filter_upwards [half_pos,u] with s hs e
    unfold F
    rw [outward_primitive x y i hs.le,e,lineField_pos x y _ hs]
    abel
  · filter_upwards [half_pos,v] with s hs e
    unfold F
    rw [inward_primitive x y i hs.le,e,lineField_neg x y _ hs,Fin.val_castSucc,b]
    ring
  intro s t
  have w : (∫ r in s..t, unite x y i.succ r) = ∫ r in s..t, lineField x y i.succ r :=
    intervalIntegral.integral_congr_ae ((unite_ae x y i.succ).mono fun _ e _ => e)
  unfold F
  rw [w,← intervalIntegral.integral_add_adjacent_intervals (h 0 s) (h s t)]
  abel

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.glue_row
