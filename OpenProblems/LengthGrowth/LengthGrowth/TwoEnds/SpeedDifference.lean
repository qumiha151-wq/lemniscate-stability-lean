import LengthGrowth.TwoEnds.RateEnvelope

/-! # A uniform, square integrable envelope for the two endpoint corrections -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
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
namespace Gauge

variable {F G : Surface a η C} {U V : Budget a η C}

variable (h : Matching.Front a) (k : 0 < η) (c : 1 ≤ C)

include h k c

omit h k c in
theorem correction_zero (P : Wing l a.w η C) (t : ℝ) (ht : 0 ≤ lengthAt l a.w t) :
    P.correction 0 t = 0 := by
  have e (i : Fin 2) (s : ℝ) (hs : 0 ≤ s) : P.low 0 i t s = 0 := by
    simp [Wing.low,map_zero,row,observe_eq _ _ hs,rep_zero s hs]
  have f (g : ℝ → ℝ) (hg : ∀ s, 0 ≤ s → g s = 0) : (∫ r in (0:ℝ)..lengthAt l a.w t, g r) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    rw [uIcc_of_le ht]
    exact fun x hx => hg x hx.1
  rw [Wing.correction,Wing.rest,Wing.pairTerm,Wing.boundaryTerm,purePart,outerPart,
    f (fun r => squarePart _ _ _ _) (by intro r hr; simp [squarePart,e _ _ hr]),
    f (fun r => stretchPart _ _) (by intro r hr; simp [stretchPart,e _ _ hr])]
  simp [Chart.contact,e _ _ ht,e _ _ (le_refl (0:ℝ))]

set_option maxHeartbeats 110000 in
theorem correction_cont (S : Strip a η C) (hx : S.In x) :
    Continuous (S.P.correction x) := by
  have f := (atEnd h k c).cont S x hx
  change Continuous (fun z : ℝ × ℝ => S.P.rest x z.1 (S.len z.1)) at f
  have g := f.comp (continuous_id' (X := ℝ) |>.prodMk (continuous_const (y := (0:ℝ))))
  have p : Continuous (fun t : ℝ => -exp (η/2*t)) := by fun_prop
  exact p.mul g

theorem speed_estimate :
    ∃ B : ℝ, 0 < B ∧ ∀ (S : Strip a η C) x y, S.In x → S.In y → ∀ t, 0 ≤ t →
      Pair (S.ratio x y) (B * ceiling S.R * fade (η/2) t)
        (S.P.correction x t) (S.P.correction y t) := by
  obtain ⟨A,p,v⟩ := (atEnd h k c).bound
  have u : 0 < a.w := by linarith [h.freq.1]
  refine ⟨A * factor a.w (η/4),mul_pos p (factor_pos u (by positivity)),
    fun S x y hx hy t ht => ?_⟩
  have e := v S x y hx hy t ht 0 ⟨le_rfl,zero_le_one.trans (S.length t)⟩
  apply (e.scale (-exp (η/2*t))).grow (S.nonneg _ _)
  rw [abs_neg,abs_of_pos (exp_pos _),mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (S.rate_envelope ht) p.le).trans_eq (by ring)

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.correction_zero
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.speed_estimate
