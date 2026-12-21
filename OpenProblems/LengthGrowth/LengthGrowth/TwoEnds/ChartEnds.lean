import LengthGrowth.TwoEnds.ArmChart

/-! # Monotone coordinate changes and disjoint spatial supports -/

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


namespace Chart
variable {b j z r : ℝ} {K V W : ℝ → ℝ}

theorem mono (hl : 1 ≤ l) (hb : |b| * Join.bound ≤ 1/2) :
    StrictMono (coord l b) := by
  apply strictMono_of_deriv_pos
  intro s
  rw [(space _ _ _).deriv]
  exact (by norm_num : (0:ℝ) < 1/2).trans_le (positive hl hb _)

theorem image (hl : 1 ≤ l) (hb : |b| * Join.bound ≤ 1/2) :
    coord l b '' Icc 0 l = Icc 0 (l+b) := by
  have h : Continuous (coord l b) := continuous_iff_continuousAt.mpr fun x =>
    (space l b x).continuousAt
  have u := (origin (w := 0) (r := 0) hl b (s := 0) (by linarith)).1
  have v := (last (w := 0) (r := 0) hl b (s := l) (by linarith)).1
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨u.ge.trans ((mono hl hb).monotone hx.1),((mono hl hb).monotone hx.2).trans v.le⟩
  · have p := intermediate_value_Icc (zero_le_one.trans hl) h.continuousOn
    rwa [u,v] at p

theorem flat (a : Profile) (hl : 1 ≤ l) (hs : l/5 < s) :
    truncated a l =ᶠ[𝓝 s] (fun _ => (1:ℝ)) := by
  filter_upwards [lt_mem_nhds hs] with x hx
  simp [truncated,core_zero hl (le_of_lt hx)]

theorem flat_jet (a : Profile) (hl : 1 ≤ l) (hs : l/5 < s) {i : ℕ} (hi : 0 < i) :
    iteratedDeriv i (truncated a l) s = 0 := by
  rw [(flat a hl hs).iteratedDeriv_eq i,iteratedDeriv_const,if_neg hi.ne']

theorem separate (a : Profile) (hl : 1 ≤ l) (b s : ℝ) :
    change 1 l b s = 0 ∨
      truncated a l s = 1 ∧ deriv (truncated a l) s = 0 := by
  by_cases hs : s ≤ 11*l/20
  · exact Or.inl (by simp [change,cutoff_out hl (.inl hs) (by decide : 0 < 1)])
  have j : l/5 < s := by linarith
  exact Or.inr ⟨(flat a hl j).eq_of_nhds,by rw [← iteratedDeriv_one,flat_jet a hl j (by decide)]⟩

end Chart
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Chart.image
#print axioms LengthGrowth.TwoEnds.Motion.Chart.flat_jet
#print axioms LengthGrowth.TwoEnds.Motion.Chart.separate
