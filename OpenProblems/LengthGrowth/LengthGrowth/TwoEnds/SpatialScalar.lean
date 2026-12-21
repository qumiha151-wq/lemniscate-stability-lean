import LengthGrowth.TwoEnds.SpatialIntegral

/-! # Continuous multiplier families from coefficient bounds on moving intervals -/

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

variable {P Q : Expression}

def Varies (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ L : ℝ → ℝ, Continuous L → (∀ t, 1 ≤ L t) →
    Continuous (fun z : ℝ × ℝ => f (L z.1) z.2)

def Sized (κ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  Varies f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ A, R ≤ A →
    ∀ x ∈ Icc 0 A, |f A x| ≤ C * κ R

theorem Bounded.sized (h : Bounded f) (c : Varies f) : Sized level f := by
  obtain ⟨C,b,k⟩ := h
  refine ⟨c,C,b.le,fun R hr A hA x hx => ?_⟩
  rw [level,mul_one]
  exact k A (hr.trans hA) x hx

theorem Tail.sized (h : Tail f) (c : Varies f) : Sized damp f := by
  obtain ⟨C,b,k⟩ := h
  refine ⟨c,C,b.le,fun R hr A hA x hx => ?_⟩
  exact (k A (hr.trans hA) x hx).trans (mul_le_mul_of_nonneg_left (damp_le hA) b.le)

def pin (L : ℝ → ℝ) (t x : ℝ) := min (max x 0) (L t)

theorem multipliers (c : Varies f) (hl : ∀ t, 1 ≤ L t) (hc : Continuous L) {B : ℝ}
    (hb : ∀ t, ∀ x ∈ Icc 0 (L t), |f (L t) x| ≤ B) :
    ∃ V : ℝ → H →L[ℂ] H, (∀ g, Continuous (fun t => V t g)) ∧ (∀ t, ‖V t‖ ≤ B) ∧
      ∀ t (g : H), ∀ᵐ x ∂half, x < L t → V t g x = (f (L t) x : ℂ) * g x := by
  have k (t x : ℝ) : pin L t x ∈ Icc 0 (L t) :=
    ⟨le_min (le_max_right _ _) (zero_le_one.trans (hl t)),min_le_right _ _⟩
  have b := (abs_nonneg _).trans (hb 0 _ (k 0 0))
  have cp : Continuous (fun z : ℝ × ℝ => pin L z.1 z.2) := by unfold pin; fun_prop
  have cf : Continuous (fun z : ℝ × ℝ => (f (L z.1) (pin L z.1 z.2) : ℂ)) :=
    Complex.continuous_ofReal.comp ((c L hc hl).comp
      (continuous_fst.prodMk cp))
  obtain ⟨V,p,n,e⟩ := coeff_family (fun t x => (f (L t) (pin L t x) : ℂ)) cf b
    (fun t x => by rw [Complex.norm_real,Real.norm_eq_abs]; exact hb t _ (k t x))
  refine ⟨V,p,n,fun t g => ?_⟩
  filter_upwards [e t g,half_pos] with x hx h j
  rw [hx,pin,max_eq_left h.le,min_eq_left j.le]

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.multipliers
