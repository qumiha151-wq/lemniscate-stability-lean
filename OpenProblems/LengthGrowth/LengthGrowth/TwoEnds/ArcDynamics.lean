import LengthGrowth.TwoEnds.ArcTower

/-! # Actual intrinsic derivatives and their equation on the same time slice -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


open Chart
namespace Wing
variable (P : Wing l a.w η C)

open Arc
variable {V : Fin 5 → ℝ → ℝ}

structure Slice (x : Sources) (t : ℝ) (p q r : ℝ → ℝ) : Prop where
  chain : Tower (lengthAt l a.w t) (P.J x t) (P.curvature x t) (P.slope x t) p q r
  second : p 0 = P.centerJet x t 2
  third : q 0 = iteratedDeriv 3 a.k 0 + P.centerJet x t 3
  equation : ∀ᵐ s ∂endMeasure (lengthAt l a.w t),
    P.timeRow x t s + Cut.motion a (lengthAt l a.w t) s =
      Differential.generator (P.curvature x t s) (P.slope x t s) (p s) (r s) (P.full x t s)
        + P.transport x t s * P.slope x t s

theorem slices (hf : Matching.Front a) (hl : 1 ≤ l)
    (hb : ∀ t, |P.move x t| * Join.bound ≤ 1/2) (e : P.Evolution x) :
    ∀ᵐ t ∂half, ∃ p q r, P.Slice x t p q r := by
  have hw : 0 ≤ a.w := by linarith [hf.freq.1]
  filter_upwards [P.samples hl hw x, e,half_pos] with t h he ht
  obtain ⟨V,d⟩ := h
  let A := lengthAt l a.w t
  let b := P.move x t
  have k : 1 ≤ A := hl.trans (length_min hw l t)
  have z : Shape.z A b 0 = 1 := by
    rw [Shape.z,(origin (w := 0) (r := 0) k b (by linarith : 0 ≤ 11*A/20)).2.1,inv_one]
  have j (i : ℕ) (hi : 0 < i) : change i A b 0 = 0 := by
    rw [change,cutoff_out k (.inl (by linarith)) hi,mul_zero]
  refine ⟨Shape.two a A b V,Shape.three a A b V,Shape.four a A b V,
    d.tower P hf hl ht.le (hb t),?_,?_,?_⟩
  · rw [Shape.two,Shape.K,(mixed_truncated hf k).2.1,Differential.second,z,j 2 (by decide),
      show V 2 0 = P.centerJet x t 2 from d.center 2]
    ring
  · rw [Shape.three,Shape.K,(truncation_germ a k).iteratedDeriv_eq 3,Differential.third,z,
      j 2 (by decide),j 3 (by decide),show V 3 0 = P.centerJet x t 3 from d.center 3]
    ring
  · have r := d.reads
    unfold endMeasure at r ⊢
    rw [← restrict_Ioo_eq_restrict_Ioc] at r ⊢
    have sub : volume.restrict (Ioo 0 A) ≤ half :=
      Measure.restrict_mono (fun _ h => h.1) le_rfl
    filter_upwards [ae_mono sub he,r,ae_restrict_mem measurableSet_Ioo] with s f g hs
    obtain ⟨u,v⟩ := d.values s (Ioo_subset_Icc_self hs)
    rw [f hs.2,← g,physical,curvature,slope,← u,← v]
    simp only [Shape.two,Shape.four,Shape.K,show (2:ℕ) = 1+1 from rfl,
      iteratedDeriv_succ,iteratedDeriv_zero]
    rfl

end Wing
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.slices
