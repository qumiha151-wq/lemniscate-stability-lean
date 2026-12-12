import LengthGrowth.ActualFlow.ShortSemigroup

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Short
open Tail Matching RealPlanes

/-- Lower and upper absolute bounds from a signed interval. -/
def minMag (l u : ℝ) := max 0 (max l (-u))
def maxMag (l u : ℝ) := max |l| |u|

theorem minMag_le {l u x : ℝ} (h : x ∈ Icc l u) : minMag l u ≤ |x| :=
  max_le (abs_nonneg _) (max_le (h.1.trans (le_abs_self _))
    ((neg_le_neg h.2).trans (neg_le_abs _)))

theorem le_maxMag {l u x : ℝ} (h : x ∈ Icc l u) : |x| ≤ maxMag l u := by
  rw [maxMag,abs_le]
  constructor
  · linarith only [h.1,neg_le_abs l,le_max_left |l| |u|]
  · exact (h.2.trans (le_abs_self _)).trans (le_max_right _ _)

/-- Bounds K₋, K₊ on |K| and F, G on the absolute unshifted components. -/
def earlyRate (Km K F G : ℝ) :=
  let d := max (1-3/2*Km^2) (3/2*K^2-1)
  max (max (d+F+G) (1+d)) (1+G) / 2

/-- K bounds |K|, U bounds |K-1|, and F, G bound the components after
translation by the circular state. -/
def lateRate (K U F G : ℝ) :=
  29/100 + 6*max (max (3/2*(K+1)*U) (U+G)) (U+F)

theorem early_rows_of_bounds {y : State} {Km K F G μ : ℝ}
    (h0 : 0 ≤ Km) (hm : Km ≤ |y 0|) (hk : |y 0| ≤ K)
    (hf : |y 2| ≤ F) (hg : |y 3| ≤ G) (hμ : earlyRate Km K F G ≤ μ) :
    EarlyRows y μ := by
  let d := max (1-3/2*Km^2) (3/2*K^2-1)
  have d0 : |1-3/2*(y 0)^2| ≤ d := by
    have l := pow_le_pow_left₀ h0 hm 2
    have r := pow_le_pow_left₀ (abs_nonneg _) hk 2
    rw [sq_abs] at l r
    rw [abs_le]
    have hl : 1-3/2*Km^2 ≤ d := le_max_left _ _
    have hr : 3/2*K^2-1 ≤ d := le_max_right _ _
    constructor <;> linarith only [l,r,hl,hr]
  change max (max (d+F+G) (1+d)) (1+G) / 2 ≤ μ at hμ
  have h := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp hμ
  rw [max_le_iff,max_le_iff] at h
  exact ⟨by linarith only [d0,hf,hg,h.1.1],by linarith only [d0,h.1.2],
    by linarith only [hg,h.2]⟩

theorem late_rows_of_bounds {y : State} {K U F G μ : ℝ}
    (hk : |y 0| ≤ K) (hu : |y 0-1| ≤ U)
    (hf : |y 2-1/2| ≤ F) (hg : |y 3+seedW| ≤ G) (hμ : lateRate K U F G ≤ μ) :
    LateRows y μ := by
  let d := max (max (3/2*(K+1)*U) (U+G)) (U+F)
  have p : 3/2*(|y 0|+1)*|y 0-1| ≤ 3/2*(K+1)*U := by
    have hp := (abs_nonneg _).trans hk
    gcongr
  have q : 3/2*(K+1)*U ≤ d := (le_max_left _ _).trans (le_max_left _ _)
  have t : U+G ≤ d := (le_max_right _ _).trans (le_max_left _ _)
  have v : U+F ≤ d := le_max_right _ _
  change 29/100 + 6*d ≤ μ at hμ
  exact ⟨by linarith only [hμ,p,q],by linarith only [hμ,t,hg,hu],
    by linarith only [hμ,v,hf,hu]⟩

theorem early_of_intervals {Y : ℝ → State} {a b l u F G μ : ℝ}
    (hμ : 0 ≤ μ) (rate : earlyRate (minMag l u) (maxMag l u) F G ≤ μ)
    (h : ∀ s ∈ Ioo a b, Y s 0 ∈ Icc l u ∧ |Y s 2| ≤ F ∧ |Y s 3| ≤ G) :
    LinearBound early Y a b μ := by
  apply early_bound hμ
  intro s hs
  obtain ⟨hk,hf,hg⟩ := h s hs
  exact early_rows_of_bounds (le_max_left _ _) (minMag_le hk) (le_maxMag hk) hf hg rate

theorem late_of_intervals {α : ℝ} (H : Root seedW α) {Y : ℝ → State} {a b l u F G μ : ℝ}
    (hμ : 0 ≤ μ) (rate : lateRate (maxMag l u) (maxMag (l-1) (u-1)) F G ≤ μ)
    (h : ∀ s ∈ Ioo a b, Y s 0 ∈ Icc l u ∧
      |Y s 2-1/2| ≤ F ∧ |Y s 3+seedW| ≤ G) : LinearBound (late H) Y a b μ := by
  apply late_bound H hμ
  intro s hs
  obtain ⟨hk,hf,hg⟩ := h s hs
  have hd : Y s 0-1 ∈ Icc (l-1) (u-1) :=
    ⟨by linarith only [hk.1],by linarith only [hk.2]⟩
  exact late_rows_of_bounds (le_maxMag hk) (le_maxMag hd) hf hg rate

end LengthGrowth.RotatingFront.Short
#print axioms LengthGrowth.RotatingFront.Short.early_of_intervals
#print axioms LengthGrowth.RotatingFront.Short.late_of_intervals
