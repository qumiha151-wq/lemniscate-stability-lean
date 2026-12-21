import LengthGrowth.TwoEnds.LinePieces

/-! # The four traces give exactly the whole-line Sobolev matching condition -/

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

/-- One-dimensional Sobolev convention via absolutely continuous representatives. -/
def WholeH4 (f : Fin 5 → ℝ → ℂ) : Prop :=
  (∀ i, MemLp (f i) 2 volume) ∧
  ∀ i : Fin 4, ∃ F : ℝ → ℂ, Continuous F ∧ F =ᵐ[volume] f i.castSucc ∧
    ∀ s t, F t - F s = ∫ r in s..t, f i.succ r

theorem Transmits.tag (t : Transmits x y) (i : Fin 4) :
    boundary x i = (-1:ℂ)^i.val * boundary y i := by
  fin_cases i
  · simpa using t.value
  · simpa using t.slope
  · simpa using t.second
  · norm_num
    exact t.third

theorem outward_primitive (x y : Jet) (i : Fin 4) {s : ℝ} (h : 0 ≤ s) :
    (∫ r in (0:ℝ)..s, lineField x y i.succ r) =
      rep (x i.castSucc) (x i.succ) s - boundary x i := by
  rw [lineField_forward x y _ h,← rep_ftc _ _ _ _ le_rfl h]
  rfl

theorem inward_primitive (x y : Jet) (i : Fin 4) {s : ℝ} (h : 0 ≤ s) :
    (∫ r in (0:ℝ)..-s, lineField x y i.succ r) =
      (-1:ℂ)^i.val * (rep (y i.castSucc) (y i.succ) s - boundary y i) := by
  rw [lineField_backward x y _ h,Fin.val_succ,pow_succ,← rep_ftc (y i.castSucc) _ _ _ le_rfl h]
  unfold boundary
  ring

theorem Transmits.whole (t : Transmits x y) : WholeH4 (lineField x y) := by
  refine ⟨lineField_l2 x y,fun i => ?_⟩
  let F (s : ℝ) := boundary x i + ∫ r in (0:ℝ)..s, lineField x y i.succ r
  have h := lineField_integrable x y i.succ
  refine ⟨F,continuous_const.add (intervalIntegral.continuous_primitive h 0),both_sides ?_ ?_,?_⟩
  · filter_upwards [half_pos,t.pos i] with s hs e
    unfold F
    rw [outward_primitive x y i hs.le,e,lineField_pos x y _ hs]
    abel
  · filter_upwards [half_pos,t.neg i] with s hs e
    unfold F
    rw [inward_primitive x y i hs.le,e,lineField_neg x y _ hs,Fin.val_castSucc,t.tag i]
    ring
  intro s u
  unfold F
  rw [← intervalIntegral.integral_add_adjacent_intervals (h 0 s) (h s u)]
  abel

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Transmits.tag
#print axioms LengthGrowth.TwoEnds.Transmits.whole
