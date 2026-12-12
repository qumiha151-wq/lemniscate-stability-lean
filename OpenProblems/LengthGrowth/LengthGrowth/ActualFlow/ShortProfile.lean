import LengthGrowth.ActualFlow.ShortGlue

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Short
open Tail Matching

theorem coarse_near : ‖coarse - checkedBoundary‖ ≤ 1/10000 := by
  have r₀ : |(-18162/100000:ℝ)-b00| ≤ 1/20000 := by norm_num [b00]
  have r₁ : |(57913/100000:ℝ)-b01| ≤ 1/20000 := by norm_num [b01]
  have r₂ : |(-87855/100000:ℝ)-b10| ≤ 1/20000 := by norm_num [b10]
  have r₃ : |(-51701/100000:ℝ)-b11| ≤ 1/20000 := by norm_num [b11]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro y
  rw [show (1:ℝ)/10000 = 1/20000+1/20000 by norm_num]
  apply le2
  · convert row_bound r₀ r₁ (coord4 y 0) (coord4 y 1) using 2
    simp [checkedBoundary,coarse]
    ring
  · convert row_bound r₂ r₃ (coord4 y 0) (coord4 y 1) using 2
    simp [checkedBoundary,coarse]
    ring

/-- The terminal plane used in short shooting, verified via the original
dyadic enclosure at the same nominal frequency. -/
def exactBoundary (a v : ℝ) (ha : 28/100 ≤ a) (ha' : a ≤ 31/100)
    (hr : 16*a^2*((5/4+2*a^2)^2-2) = seedW^2)
    (hv : v = 5/4+2*a^2-seedW/(4*a)) : Boundary where
  test := boundary seedW a v
  norm := by
    obtain ⟨lo,hi⟩ := seedW_bounds
    have ha₀ : 0 < a := by linarith
    have hw : |seedW| ≤ 12/100 := abs_le.mpr ⟨by linarith,hi⟩
    have ha₂ : |a| ≤ 1/3 := abs_le.mpr ⟨by linarith,by linarith⟩
    have l : 0 ≤ seedW/(4*a) := div_nonneg (by linarith) (by positivity)
    have h : seedW/(4*a) ≤ 11/100 :=
      (div_le_iff₀ (by positivity : 0 < 4*a)).mpr (by linarith)
    exact boundary_bound hw ha₂ (by nlinarith only [hv,h,sq_nonneg a])
      (by nlinarith only [hv,ha₀,ha',l])
  close := by
    rw [←sub_add_sub_cancel coarse checkedBoundary (boundary seedW a v)]
    apply (norm_add_le _ _).trans
    exact (add_le_add coarse_near (checked_close a v ha ha' hr hv)).trans (by norm_num)

variable {m : Endpoint}

/-- The actual full-line profile coincides exactly with the selected
physical finite segment and has the stated rate from arclength 48. -/
def Realized (p : FiniteArc m) : Prop :=
  ∃ (a : Profile) (v : V2), ‖v‖ ≤ shot ∧
    a.k 0 = 0 ∧ a.F 0 = 0 ∧ a.G 0 = 0 ∧
    a.w = seedW + m.z v ∧
    (∀ s ∈ Icc (0 : ℝ) 48, profileState a s = p.y v s) ∧
    (∀ s, 0 ≤ s → profileState a (-s) = flip (profileState a s)) ∧
    ∀ t, 0 ≤ t → ‖readout (profileState a (48+t))‖ ≤ tube*Real.exp (-t/5)

theorem profile_of_sharp (p : FiniteArc m) {a v : ℝ}
    (ha : 28/100 ≤ a) (ha' : a ≤ 31/100)
    (hr : 16*a^2*((5/4+2*a^2)^2-2) = seedW^2)
    (hv : v = 5/4+2*a^2-seedW/(4*a))
    {d : LinearData V4} (c : Sharp d) (A : d.A = linear seedW)
    (ker : ∀ x, boundary seedW a v x = 0 → d.S x = x) : Realized p := by
  obtain ⟨b,u,hu,arc,odd,tail⟩ :=
    profile p c A (exactBoundary a v ha ha' hr hv) ker
  have start := odd 0 le_rfl
  rw [neg_zero] at start
  have k : b.k 0 = -b.k 0 := congrFun start 0
  have f : b.F 0 = -b.F 0 := congrFun start 2
  have g : b.G 0 = -b.G 0 := congrFun start 3
  have freq : b.w = p.y u 48 4 := congrFun (arc 48 ⟨by norm_num,le_rfl⟩) 4
  exact ⟨b,u,hu,by linarith only [k],by linarith only [f],by linarith only [g],
    freq.trans (p.frequency u hu),arc,odd,tail⟩

end LengthGrowth.RotatingFront.Short
#print axioms LengthGrowth.RotatingFront.Short.exactBoundary
#print axioms LengthGrowth.RotatingFront.Short.profile_of_sharp
