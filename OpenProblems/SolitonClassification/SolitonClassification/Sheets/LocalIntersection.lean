import SolitonClassification.Sheets.PhysicalGraph

/-! # A physical local intersection with existence, uniqueness and transversality -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Series

open LocalArc

def meet (s : Series) (d e : ℕ → ℝ) (n : ℕ) (x y : ℝ) :=
  arcPoint (s.g n) (d n) x=arcPoint (s.g n) (e n) (-y)

def transverse (s : Series) (d e : ℕ → ℝ) (n : ℕ) (x y : ℝ) :=
  Transverse (s.p n) (arclength (s.g n) (arcTime (s.p n) (d n) x))
    (arclength (s.g n) (arcTime (s.p n) (e n) (-y)))

def Crosses (s : Series) (d e : ℕ → ℝ) (t : ℝ) :=
  ∀ J∈𝓝 t, ∃ I∈𝓝 t, I ⊆ J ∧ ∀ᶠ n in atTop,
    (∃ x∈I, ∃ y∈I, s.meet d e n x y) ∧
    ∀ x∈I, ∀ y∈I, s.meet d e n x y →
      s.transverse d e n x y ∧ ∀ u∈I, ∀ v∈I, s.meet d e n u v → u=x ∧ v=y

variable {s : Series} {θ t : ℝ} {a d b e : ℕ → ℝ}

theorem hit_iff (k : Zero θ) {n : ℕ} (p : rigid (s.p n) (a n)=rigid (s.p n) (b n))
    (x y : ℝ) :
    Hit (s.leftArc θ a d n) (reverse (s.rightArc θ a d b e) n) x y ↔ s.meet d e n x y := by
  unfold leftArc rightArc reverse lane meet
  rw [reset_sign,graph_eq k.unit,zoom_eq _ p]

theorem Isolated.physical (h : s.Isolated θ a d b e t) (k : Zero θ)
    (p : ∀ᶠ n in atTop, rigid (s.p n) (a n)=rigid (s.p n) (b n)) :
    s.Crosses d e t := by
  intro J j
  obtain ⟨l,r,i,w,g⟩ := h J j
  refine ⟨Icc l r,Icc_mem_nhds i.1 i.2,w,?_⟩
  filter_upwards [g,p] with n z m
  have u := hit_iff (d:=d) (e:=e) k m
  obtain ⟨⟨x,f,y,q,v⟩,r⟩ := z
  refine ⟨⟨x,f,y,q,(u x y).mp v⟩,?_⟩
  intro a₁ h₁ a₂ h₂ o
  obtain ⟨d₁,d₂⟩ := r _ h₁ _ h₂ ((u _ _).mpr o)
  refine ⟨?_,fun a₃ h₃ a₄ h₄ t₁ => d₂ _ h₃ _ h₄ ((u _ _).mpr t₁)⟩
  unfold leftArc rightArc reverse lane at d₁
  rw [reset_sign] at d₁
  exact physical_det _ m _ _ _ _ _ _ _ d₁

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.hit_iff
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Isolated.physical
