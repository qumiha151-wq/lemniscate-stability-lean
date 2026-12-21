import LengthGrowth.TwoEnds.WeightedRow

/-! # Uniform continuous spatial operators on intervals with a common lower length -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Quarter
namespace Cut
variable {A s : ℝ}

variable {F : (Fin 4 → ℝ) → ℝ}

variable {f g : ℝ → ℝ → ℝ}

variable {κ μ : ℝ → ℝ}

abbrev Expression := ℝ → LowJet → ℝ → ℂ

structure Action (L : ℝ → ℝ) (B : ℝ) (E : Expression) where
  T : ℝ → LowJet →L[ℂ] H
  path : ∀ d, Continuous (fun t => T t d)
  bound : ∀ t, ‖T t‖ ≤ B
  formula : ∀ t d, ∀ᵐ x ∂half, x < L t → T t d x = E (L t) d x

def Acts (κ : ℝ → ℝ) (E : Expression) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ L : ℝ → ℝ, Continuous L →
    (∀ t, R ≤ L t) → Nonempty (Action L (C * κ R) E)

def level (_ : ℝ) : ℝ := 1

theorem fixed (T : LowJet →L[ℂ] H) (F : LowJet → ℝ → ℂ)
    (h : ∀ d, ⇑(T d) =ᵐ[half] F d) : Acts level (fun _ => F) := by
  refine ⟨‖T‖,norm_nonneg _,fun R _ L _ _ =>
    ⟨fun _ => T,fun _ => continuous_const,fun t => by rw [level,mul_one],?_⟩⟩
  intro t d
  filter_upwards [h d] with x hx _
  exact hx

theorem entry (i : Fin 3) : Acts level (fun _ d x => d i x) :=
  fixed (pick i) (fun d x => d i x) (fun _ => EventuallyEq.rfl)

theorem contact : Acts level (fun _ d x => (damp x : ℂ) * tag d) := by
  obtain ⟨T,k⟩ := weight_contact
  exact fixed T _ k

variable {P Q : Expression}

theorem Acts.add (h : Acts κ P) (k : Acts κ Q) :
    Acts κ (fun A d x => P A d x + Q A d x) := by
  obtain ⟨C,c,p⟩ := h
  obtain ⟨D,b,q⟩ := k
  refine ⟨C+D,add_nonneg c b,fun R hr L hc hl => ?_⟩
  obtain ⟨U⟩ := p R hr L hc hl
  obtain ⟨V⟩ := q R hr L hc hl
  refine ⟨fun t => U.T t + V.T t,fun d => (U.path d).add (V.path d),?_,?_⟩
  · intro t
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (U.bound t) (V.bound t))
  intro t d
  filter_upwards [Lp.coeFn_add (U.T t d) (V.T t d),U.formula t d,V.formula t d] with x e u v hx
  change (U.T t d + V.T t d) x = _
  rw [e,Pi.add_apply,u hx,v hx]

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.entry
#print axioms LengthGrowth.TwoEnds.Cut.contact
#print axioms LengthGrowth.TwoEnds.Cut.Acts.add
