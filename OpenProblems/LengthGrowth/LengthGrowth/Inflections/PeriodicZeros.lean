import LengthGrowth.Inflections.EvolvingZeros

/-! # Counting zeros on a half-open period independently of the starting point -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

def zeros (f : ℝ → ℝ) (a P : ℝ) := {x ∈ Ico a (a+P) | f x = 0}

theorem zero_count {P : ℝ} (p : 0 < P) {f : ℝ → ℝ} (v : Function.Periodic f P)
    (a b : ℝ) : (zeros f a P).ncard = (zeros f b P).ncard := by
  suffices BijOn (toIcoMod p b) (zeros f a P) (zeros f b P) from this.ncard_eq
  have e (c z : ℝ) : f (toIcoMod p c z) = f z := v.sub_zsmul_eq _
  refine ⟨fun x i => ⟨toIcoMod_mem_Ico p b x,(e b x).trans i.2⟩,?_,?_⟩
  · intro x ix y iy h
    have h' := congrArg (toIcoMod p a) h
    rwa [toIcoMod_toIcoMod,toIcoMod_toIcoMod,(toIcoMod_eq_self p).mpr ix.1,
      (toIcoMod_eq_self p).mpr iy.1] at h'
  intro x i
  exact ⟨toIcoMod p a x,⟨toIcoMod_mem_Ico p a x,(e a x).trans i.2⟩,
    (toIcoMod_toIcoMod p b a x).trans ((toIcoMod_eq_self p).mpr i.1)⟩

theorem double_count {f : ℝ → ℝ} (v : ∀ x, f (x+2) = -f x)
    (h : (zeros f 0 2).ncard = 3) : (zeros f 0 4).ncard = 6 := by
  let z := zeros f 0 2
  have g : (zeros f 2 2).ncard = 3 := by
    have b : BijOn (fun x => x+2) z (zeros f 2 2) := by
      refine ⟨?_,fun _ _ _ _ e => add_right_cancel e,?_⟩
      · rintro x ⟨⟨i,j⟩,e⟩
        exact ⟨⟨by linarith,by linarith⟩,by simp [v,e]⟩
      rintro y ⟨⟨i,j⟩,e⟩
      have u := v (y-2)
      rw [sub_add_cancel,e] at u
      exact ⟨y-2,⟨⟨by linarith,by linarith⟩,by linarith⟩,sub_add_cancel y 2⟩
    exact b.ncard_eq.symm.trans h
  have d : Disjoint z (zeros f 2 2) := by
    rw [Set.disjoint_left]
    rintro x ⟨⟨_,i⟩,_⟩ ⟨⟨j,_⟩,_⟩
    linarith
  have m : zeros f 0 4 = z ∪ zeros f 2 2 := by
    ext x
    simp only [z,zeros,Set.mem_ofPred,Set.mem_Ico,Set.mem_union]
    constructor
    · rintro ⟨⟨i,j⟩,e⟩
      rcases lt_or_ge x 2 with r|r
      · exact Or.inl ⟨⟨i,by linarith⟩,e⟩
      exact Or.inr ⟨⟨r,by linarith⟩,e⟩
    rintro (⟨⟨i,j⟩,e⟩|⟨⟨i,j⟩,e⟩) <;> exact ⟨⟨by linarith,by linarith⟩,e⟩
  rw [m,Set.ncard_union_eq d (finite_of_ncard_pos (by unfold z; omega))
    (finite_of_ncard_pos (by omega)),g]
  exact congrArg (· + 3) h

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.zero_count
#print axioms LengthGrowth.Inflections.double_count
