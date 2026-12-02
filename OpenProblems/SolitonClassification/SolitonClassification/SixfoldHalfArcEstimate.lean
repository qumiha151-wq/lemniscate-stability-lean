import SolitonClassification.SixfoldArcRange

namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
noncomputable section
open Set

private theorem rise {f v : ℝ → ℝ} {x y m : ℝ} (hxy : x≤y)
    (hd : ∀s∈Icc x y, HasDerivAt f (v s) s) (hv : ∀s∈Icc x y, m≤v s) :
    m*(y-x) ≤ f y-f x := by
  rcases hxy.eq_or_lt with rfl|h
  · simp
  obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope f v h
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => hd s ⟨hs.1.le,hs.2.le⟩)
  apply (le_div_iff₀ (sub_pos.mpr h)).mp
  rw [← heq];exact hv t ⟨ht.1.le,ht.2.le⟩

/-- Vertical separation from the initial seam using the signed tangent and one interior height. -/
theorem positive_height {f v : ℝ → ℝ} {h : ℝ} (hh : 0<h) (small : 8*h<0.08)
    (hf : ∀s∈Icc 0 (336*h),HasDerivAt f (v s) s)
    (speed : ∀s, |v s|≤1)
    (h0 : f 0=0) (height : 0.08≤f (264*h))
    (initial : ∀s∈Icc 0 (40*h),1/2≤v s)
    (front : ∀s∈Icc (40*h) (96*h),0≤v s)
    (mid : ∀s∈Icc (112*h) (256*h),v s≤0)
    (rear : ∀s∈Icc (272*h) (336*h),0≤v s) :
    ∀s∈Ioc 0 (336*h),0<f s := by
  have inc {x y m : ℝ} (hx : 0≤x) (hxy : x≤y) (hy : y≤336*h)
      (hv : ∀s∈Icc x y,m≤v s) : m*(y-x) ≤f y-f x :=
    rise hxy (fun s hs => hf s ⟨hx.trans hs.1,hs.2.trans hy⟩) hv
  have dec {x y m : ℝ} (hx : 0≤x) (hxy : x≤y) (hy : y≤336*h)
      (hv : ∀s∈Icc x y,v s≤m) : f y-f x≤m*(y-x) := by
    have z := rise (f:=fun s => -f s) (v:=fun s => -v s) (m:=-m) hxy
      (fun s hs => (hf s ⟨hx.trans hs.1,hs.2.trans hy⟩).neg)
      (fun s hs => neg_le_neg (hv s hs))
    linarith
  have left (s : ℝ) (hs : s∈Icc 0 (40*h)) : s/2≤f s := by
    have z := inc (m:=1/2) (x:=0) le_rfl hs.1 (y:=s) (by linarith [hs.2])
      (fun t ht => initial t ⟨ht.1,ht.2.trans hs.2⟩)
    linarith
  have hi40 := left _ ⟨by linarith,le_rfl⟩
  have posfront (s : ℝ) (hs : s∈Icc (40*h) (96*h)) : 20*h≤f s := by
    have z := inc (m:=0) (by linarith) hs.1 (by linarith [hs.2])
      (fun t ht => front t ⟨ht.1,ht.2.trans hs.2⟩)
    linarith
  have hi96 := posfront _ ⟨by linarith,le_rfl⟩
  have midpos (s : ℝ) (hs : s∈Icc (256*h) (272*h)) : 0<f s := by
    by_cases before : s≤264*h
    · have z := dec (m:=1) (by linarith [hs.1]) before (by linarith)
        (fun t _ => (abs_le.mp (speed t)).2)
      linarith [hs.1]
    · have z := inc (m:=-1) (by linarith) (le_of_not_ge before) (by linarith [hs.2])
        (fun t _ => (abs_le.mp (speed t)).1)
      linarith [hs.2]
  intro s hs
  by_cases b40 : s≤40*h
  · linarith [left s ⟨hs.1.le,b40⟩,hs.1]
  by_cases b96 : s≤96*h
  · linarith [posfront s ⟨le_of_not_ge b40,b96⟩]
  by_cases b112 : s≤112*h
  · have z := inc (m:=-1) (by linarith) (le_of_not_ge b96) (by linarith)
        (fun t _ => (abs_le.mp (speed t)).1)
    linarith
  by_cases b256 : s≤256*h
  · have z := dec (m:=0) hs.1.le b256 (by linarith)
        (fun t ht => mid t ⟨(le_of_not_ge b112).trans ht.1,ht.2⟩)
    linarith [midpos (256*h) ⟨le_rfl,by linarith⟩]
  by_cases b272 : s≤272*h
  · exact midpos _ ⟨le_of_not_ge b256,b272⟩
  · have z := inc (m:=0) (by linarith) (le_of_not_ge b272) hs.2
        (fun t ht => rear t ⟨ht.1,ht.2.trans hs.2⟩)
    linarith [midpos (272*h) ⟨by linarith,le_rfl⟩]

#print axioms positive_height
end
end ClosedSimilarity.AxisReturn.Sixfold.Tape
