import LengthGrowth.ActualFlow.ArcExpand

/-! Continuous even and odd reflections of an arc and their integral formulas. -/

noncomputable section
open Set MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join

def reversePair (R : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ R then f x else f (2*R-x)

def reverseOdd (R : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ R then f x else -f (2*R-x)

variable {R x : ℝ} {f : ℝ → ℝ}

theorem reversePair_left (hx : x ≤ R) : reversePair R f x = f x := if_pos hx
theorem reverseOdd_left (hx : x ≤ R) : reverseOdd R f x = f x := if_pos hx

theorem reversePair_right (hx : R ≤ x) : reversePair R f x = f (2*R-x) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    rw [reversePair_left le_rfl, show 2*R-R = R by ring]
  exact if_neg h.not_ge

theorem reverseOdd_right (he : f R = 0) (hx : R ≤ x) : reverseOdd R f x = -f (2*R-x) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    rw [reverseOdd_left le_rfl, show 2*R-R = R by ring, he, neg_zero]
  exact if_neg h.not_ge

private theorem mirror_cont (hR : 1 ≤ R) {g F : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 R)) (hg : ContinuousOn g (Icc 0 R))
    (hl : ∀ x, x ≤ R → F x = f x) (hr : ∀ x, R ≤ x → F x = g (2*R-x)) :
    ContinuousOn F (Icc 0 (2*R)) := by
  have h₁ : ContinuousOn F (Icc 0 R) := hf.congr fun x hx => hl x hx.2
  have e : MapsTo (fun x => 2*R-x) (Icc R (2*R)) (Icc 0 R) := by
    intro x hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h₂ : ContinuousOn F (Icc R (2*R)) :=
    (hg.comp (continuousOn_const.sub continuousOn_id) e).congr fun x hx => hr x hx.1
  rw [← Icc_union_Icc_eq_Icc (zero_le_one.trans hR) (show R ≤ 2*R by linarith)]
  exact h₁.union_of_isClosed h₂ isClosed_Icc isClosed_Icc

theorem reversePair_cont (hR : 1 ≤ R) (hf : ContinuousOn f (Icc 0 R)) :
    ContinuousOn (reversePair R f) (Icc 0 (2*R)) :=
  mirror_cont hR hf hf (fun _ => reversePair_left) (fun _ => reversePair_right)

theorem reverseOdd_cont (hR : 1 ≤ R) (hf : ContinuousOn f (Icc 0 R)) (he : f R = 0) :
    ContinuousOn (reverseOdd R f) (Icc 0 (2*R)) :=
  mirror_cont hR hf hf.neg (fun _ => reverseOdd_left) (fun _ => reverseOdd_right he)

private theorem mirror_integral (hR : 1 ≤ R) {g F : ℝ → ℝ}
    (c : ContinuousOn F (Icc 0 (2*R)))
    (hl : ∀ x, x ≤ R → F x = f x) (hr : ∀ x, R ≤ x → F x = g (2*R-x))
    (j : ℝ → ℝ) (hj : Continuous j) :
    (∫ x in (0:ℝ)..2*R, j (F x)) = (∫ x in (0:ℝ)..R, j (f x)) +
      ∫ x in (0:ℝ)..R, j (g x) := by
  have h := zero_le_one.trans hR
  have h' : R ≤ 2*R := by linarith
  have t : ContinuousOn (fun x => j (F x)) (Icc 0 (2*R)) := hj.comp_continuousOn c
  have a : ContinuousOn (fun x => j (F x)) (uIcc 0 R) := by
    rw [uIcc_of_le h]
    exact t.mono (Icc_subset_Icc le_rfl h')
  have b : ContinuousOn (fun x => j (F x)) (uIcc R (2*R)) := by
    rw [uIcc_of_le h']
    exact t.mono (Icc_subset_Icc h le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals a.intervalIntegrable b.intervalIntegrable]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le h]
    exact fun x hx => congrArg j (hl x hx.2)
  · calc
      _ = ∫ x in R..2*R, j (g (2*R-x)) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le h']
        exact fun x hx => congrArg j (hr x hx.1)
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left (fun x => j (g x)) (2*R),
          sub_self, show 2*R-R = R by ring]

theorem pair_integral (hR : 1 ≤ R) (hf : ContinuousOn f (Icc 0 R))
    (j : ℝ → ℝ) (hj : Continuous j) :
    (∫ x in (0:ℝ)..2*R, j (reversePair R f x)) = 2 * (∫ x in (0:ℝ)..R, j (f x)) := by
  rw [two_mul (∫ x in (0:ℝ)..R, j (f x))]
  exact mirror_integral hR (reversePair_cont hR hf)
    (fun _ => reversePair_left) (fun _ => reversePair_right) j hj

theorem odd_integral (hR : 1 ≤ R) (hf : ContinuousOn f (Icc 0 R)) (he : f R = 0)
    (j : ℝ → ℝ) (hj : Continuous j) :
    (∫ x in (0:ℝ)..2*R, j (reverseOdd R f x)) =
      (∫ x in (0:ℝ)..R, j (f x)) + (∫ x in (0:ℝ)..R, j (-f x)) :=
  mirror_integral (g := fun x => -f x) hR (reverseOdd_cont hR hf he)
    (fun _ => reverseOdd_left) (fun _ => reverseOdd_right he) j hj

#print axioms reversePair_cont
#print axioms reverseOdd_cont
#print axioms pair_integral
#print axioms odd_integral

end LengthGrowth.RotatingFront.Rows.Join
