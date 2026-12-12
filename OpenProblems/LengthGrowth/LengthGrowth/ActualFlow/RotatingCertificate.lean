import LengthGrowth.ActualFlow.RotatingTable
import LengthGrowth.ActualFlow.TailDyadic

noncomputable section
namespace LengthGrowth.RotatingFront.Matching
open Tail

abbrev FrontTable := Table 896 seedW checkedBoundary

/-- The further estimates are the same tests as in check_front.py.
They will only be needed for the number of simple zeros. -/
structure SignTests (T : FrontTable) : Prop where
  pbound : ∀ i : Fin 896, ∀ t ∈ I, |(T.slab i).q t 1| ≤ 3
  separated : ∀ i : Fin 896, 1/2 ≤ |T.p i.castSucc 0| ∨ 6/5 ≤ |T.p i.castSucc 1|
  side : ∀ i : Fin 896, if i.val < 20 then 20*T.p i.succ 0 < -1 else 1 < 20*T.p i.succ 0

structure Front (a : Profile) : Prop where
  origin : a.k 0 = 0 ∧ a.F 0 = 0 ∧ a.G 0 = 0
  slope : -2377542/10^6 < a.p 0 ∧ a.p 0 < -2377541/10^6
  freq : 115035/10^6 < a.w ∧ a.w < 115036/10^6
  parity : ∀ s : ℝ, a.k (-s) = -a.k s ∧ a.p (-s) = a.p s ∧
    a.F (-s) = -a.F s ∧ a.G (-s) = -a.G s
  decay : ∀ s, 112 ≤ s →
    ‖(![a.k s-1,a.p s,a.F s-1/2,a.G s+a.w] : V4)‖ ≤
      (2/10^10) * Real.exp (-(s-112)/8)

theorem Traces.front {T : FrontTable} {a : Profile} (h : Traces T a) : Front a := by
  refine ⟨h.origin,?_,?_,?_,?_⟩
  · have b := abs_le.mp h.slope
    unfold seedP radius at b
    constructor <;> linarith
  · have b := abs_le.mp h.freq
    unfold seedW radius at b
    constructor <;> linarith
  · have pos (t : ℝ) (ht : 0 ≤ t) :
        a.k (-t) = -a.k t ∧ a.p (-t) = a.p t ∧ a.F (-t) = -a.F t ∧ a.G (-t) = -a.G t := by
      have e := h.parity t ht
      exact ⟨congrFun e 0, congrFun e 1, congrFun e 2, congrFun e 3⟩
    intro s
    rcases le_total 0 s with hs|hs
    · exact pos s hs
    have hn := pos (-s) (by linarith)
    rw [neg_neg] at hn
    obtain ⟨k,p,f,g⟩ := hn
    exact ⟨by linarith, p.symm, by linarith, by linarith⟩
  · intro s hs
    have q := h.far s (by norm_num; linarith)
    rw [show -(8*s-(↑(896:ℕ):ℝ))/64 = -(s-112)/8 by norm_num; ring] at q
    exact q

/-- No continuous or spectral data are required beyond a nominal table. -/
theorem profile_of_table (T : FrontTable) :
    ∃ a : Profile, Front a ∧ Traces T a := by
  obtain ⟨a,h⟩ := T.realize seedW_bounds.1 seedW_bounds.2 checked_close
  exact ⟨a,h.front,h⟩

theorem Front.tail_positive {a : Profile} (h : Front a) {s : ℝ} (hs : 112 ≤ s) :
    0 < a.k s := by
  have b := (coord4 _ 0).trans (h.decay s hs)
  have c : |a.k s-1| ≤ 2/10^10 := b.trans
    (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith)))
  linarith [(abs_le.mp c).1]

end LengthGrowth.RotatingFront.Matching
#print axioms LengthGrowth.RotatingFront.Matching.profile_of_table
#print axioms LengthGrowth.RotatingFront.Matching.Front.tail_positive
