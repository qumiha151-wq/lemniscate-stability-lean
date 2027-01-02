module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Recombining two interval-enclosed half orbits at a minimum.
The hypothesis on the sign of the third coordinate is needed only at zeros. -/
public noncomputable section
open Set
namespace FiveQuestions.ShotMatch

def middle := Icc (27/8 : ℝ) (47/8)
def first := Icc (32/8 : ℝ) (33/8)
def second := Icc (43/8 : ℝ) (45/8)

structure Chart (F G : ℝ → ℝ) : Prop where
  strict : StrictAntiOn F middle
  roots : ∀ t ∈ middle, G t = 0 → t ∈ first ∨ t ∈ second
  left : StrictMonoOn G first
  right : StrictAntiOn G second

/-- An observed stationary point either has an outer reading, or has
the two prescribed readings of the inner chart. -/
def Seen (F G : ℝ → ℝ) (t f g : ℝ) :=
  g < -(3/32) ∨ (g < 3/32 ∧ t ∈ middle ∧ F t = f ∧ G t = g)

theorem upper {F G : ℝ → ℝ} {t f g : ℝ} (h : Seen F G t f g) : g < 3/32 := by
  rcases h with h|h
  · linarith only [h]
  · exact h.1

theorem inward {F G : ℝ → ℝ} {t u f g : ℝ} (h : Seen F G t f g)
    (h' : Seen F G u f (-g)) : t ∈ middle ∧ F t = f ∧ G t = g := by
  rcases h with h|h
  · linarith only [h,upper h']
  · exact h.2

theorem reflect {F G : ℝ → ℝ} {t u f g : ℝ} (C : Chart F G)
    (h : Seen F G t f g) (h' : Seen F G u f (-g)) :
    t = u ∧ g = 0 ∧ t ∈ middle ∧ G t = 0 := by
  obtain ⟨ht,hft,hgt⟩ := inward h h'
  have hh : Seen F G t f (- -g) := by simpa only [neg_neg] using h
  obtain ⟨hu,hfu,hgu⟩ := inward h' hh
  have eq := C.strict.injOn ht hu (hft.trans hfu.symm)
  rw [← eq] at hgu
  exact ⟨eq,by linarith only [hgt,hgu],ht,by linarith only [hgt,hgu]⟩

theorem exhaust {F G : ℝ → ℝ} {t u f g A B : ℝ} (C : Chart F G)
    (h : Seen F G t f g) (h' : Seen F G u f (-g))
    (ha : A ∈ first) (hb : B ∈ second) (za : G A = 0) (zb : G B = 0) :
    t = u ∧ g = 0 ∧ (t = A ∨ t = B) := by
  obtain ⟨eq,hg,ht,hz⟩ := reflect C h h'
  refine ⟨eq,hg,?_⟩
  rcases C.roots t ht hz with h₁|h₂
  · exact Or.inl (C.left.injOn h₁ ha (hz.trans za.symm))
  · exact Or.inr (C.right.injOn h₂ hb (hz.trans zb.symm))

#print axioms upper
#print axioms inward
#print axioms reflect
#print axioms exhaust
end FiveQuestions.ShotMatch
