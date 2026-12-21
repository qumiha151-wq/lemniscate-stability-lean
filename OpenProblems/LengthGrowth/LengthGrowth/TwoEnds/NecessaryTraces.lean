import LengthGrowth.TwoEnds.WholeSobolev

/-! # The whole-line condition recovers half-line derivatives and all four traces -/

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

theorem identify_rep (f g : H) {u : ℝ → ℂ} (a : u =ᵐ[half] ⇑f)
    (b : ∀ s : ℝ, 0 ≤ s → u s - u 0 = rep f g s - rep f g 0) :
    rep f g =ᵐ[half] ⇑f ∧ rep f g 0 = u 0 := by
  have e (s : ℝ) (hs : 0 ≤ s) : rep f g s = u s := by
    refine rep_eq f g a (Filter.EventuallyEq.rfl : ⇑g =ᵐ[half] ⇑g) ?_ s hs
    intro p q hp hq
    rw [← rep_ftc f g p q hp hq]
    rw [← sub_sub_sub_cancel_right (u q) (u p) (u 0),b q (hp.trans hq),b p hp,
        sub_sub_sub_cancel_right]
  refine ⟨?_,e 0 le_rfl⟩
  filter_upwards [half_pos,a] with s hs h
  exact (e s hs.le).trans h

theorem line_restrict (t : WholeH4 (lineField x y)) (i : Fin 4) :
    (rep (x i.castSucc) (x i.succ) =ᵐ[half] ⇑(x i.castSucc)) ∧
    (rep (y i.castSucc) (y i.succ) =ᵐ[half] ⇑(y i.castSucc)) ∧
    boundary x i = (-1:ℂ)^i.val * boundary y i := by
  obtain ⟨F,_,e,p⟩ := t.2 i
  have z : (-1:ℂ)^i.val * (-1:ℂ)^i.val = 1 := by
    rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  have a : F =ᵐ[half] ⇑(x i.castSucc) := by
    filter_upwards [half_pos,ae_restrict_of_ae e] with s hs h
    rw [h,lineField_pos _ _ _ hs]
  have b : (fun s => (-1:ℂ)^i.val * F (-s)) =ᵐ[half] ⇑(y i.castSucc) := by
    have k := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae e
    filter_upwards [half_pos,ae_restrict_of_ae k] with s hs h
    change F (-s) = _ at h
    rw [h,lineField_neg _ _ _ hs,Fin.val_castSucc,← mul_assoc,z,one_mul]
  obtain ⟨cx,dx⟩ := identify_rep _ (x i.succ) a
    (fun s hs => (p 0 s).trans (outward_primitive x y i hs))
  obtain ⟨cy,dy⟩ := identify_rep _ (y i.succ) b (by
    intro s hs
    rw [neg_zero,← mul_sub,p,inward_primitive x y i hs,← mul_assoc,z,one_mul]
    rfl)
  rw [neg_zero] at dy
  exact ⟨cx,cy,by rw [boundary,boundary,dx,dy,← mul_assoc,z,one_mul]⟩

theorem whole_iff : WholeH4 (lineField x y) ↔ Transmits x y := by
  refine ⟨fun t => ?_,Transmits.whole⟩
  have h := line_restrict t
  refine ⟨fun i => (h i).1,fun i => (h i).2.1,?_,?_,?_,?_⟩
  · simpa using (h 0).2.2
  · simpa using (h 1).2.2
  · simpa using (h 2).2.2
  · simpa [pow_succ] using (h 3).2.2

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.line_restrict
#print axioms LengthGrowth.TwoEnds.whole_iff
