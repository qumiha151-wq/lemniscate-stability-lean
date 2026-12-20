import LengthGrowth.TwoEnds.UniformRepair

/-! # Exact initial closure in every turning class with six transverse inflection parameters -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows LengthGrowth.RotatingFront.Rows.Join

open Real

variable {a : Profile} {M L R : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

open LengthGrowth.Inflections

structure Initial (a : Profile) (n : ℤ) (M L : ℝ) (u : ℝ → ℝ) : Prop where
  left : 384 ≤ M
  right : 384 ≤ L
  span : L-M=n*π
  matched : Matched n M L (joinedCut a M L+u)
  cont : Continuous (joinedCut a M L+u)
  axis : ∀ α x₀ y₀, OnAxis n M L (joinedCut a M L+u) α x₀ y₀
  six : SixSimple (folded ((joinedCut a M L+u) ∘ across M L))

theorem initial (ha : Matching.Front a) (c : Clear a) (m : 384 ≤ M) (l : 384 ≤ L)
    (i : L-M=n*π) {d : ℝ} {u : ℝ → ℝ} (b : d ≤ 1/100) (h : FixedSize u L d)
    (e : Matched n M L (joinedCut a M L+u)) : Initial a n M L u := by
  have k := (cut_continuous ha (by linarith : 1 ≤ M) (by linarith : 1 ≤ L)).add h.1.continuous
  refine ⟨m,l,i,e,k,fun α x y => (axis_iff k n M L α x y).mpr e,?_⟩
  have r := (c.safe_cut ha m l).roots (c.robust ha) (by linarith) (by linarith)
    (h.1.differentiable (by norm_num))
    (fun x _ => by simpa only [iteratedDeriv_zero] using (h.2.2 x 0 (by norm_num)).trans b)
    (fun x _ => by simpa only [iteratedDeriv_one] using (h.2.2 x 1 (by norm_num)).trans b)
  exact (r.reparam (across_arc (by linarith))).six

theorem initial_matching :
    ∃ (a : Profile) (D : ℝ), Matching.Front a ∧ Clear a ∧ 0 < D ∧
      ∀ᶠ R : ℝ in atTop, ∀ M ∈ Icc (R/2) (2*R), ∀ L ∈ Icc (R/2) (2*R),
        ∀ n : ℤ, L-M=n*π → ∃ u : ℝ → ℝ,
          FixedSize u L (D*exp (-R/256)/L) ∧ Initial a n M L u := by
  obtain ⟨a,p,c⟩ := clear_profile
  obtain ⟨D,d,t⟩ := uniform_repair p
  refine ⟨a,D,p,c,d,?_⟩
  filter_upwards [eventually_ge_atTop (768:ℝ),t] with R hr h
  intro M m L l n i
  obtain ⟨b,u,v,e⟩ := h M m L l n i
  exact ⟨u,v,initial p c (by linarith [m.1]) (by linarith [l.1]) i b v e⟩

theorem all_initial_turns :
    ∃ (a : Profile) (D : ℝ), Matching.Front a ∧ Clear a ∧ 0 < D ∧
      ∀ n : ℤ, ∀ᶠ R : ℝ in atTop, ∃ u : ℝ → ℝ,
        FixedSize u (plusEnd n R) (D*exp (-R/256)/plusEnd n R) ∧
          Initial a n (minusEnd n R) (plusEnd n R) u := by
  obtain ⟨a,D,p,c,d,t⟩ := initial_matching
  refine ⟨a,D,p,c,d,fun n => ?_⟩
  filter_upwards [end_window n,t] with R r h
  exact h _ r.1 _ r.2.1 n r.2.2

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.initial
#print axioms LengthGrowth.TwoEnds.initial_matching
#print axioms LengthGrowth.TwoEnds.all_initial_turns
