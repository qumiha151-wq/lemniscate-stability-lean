import SolitonClassification.NearMinimum.NormalizedSheets

/-! # Exact congruence or a nontrivial normalized response -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (endTime density waveHeight)

variable {j : ℕ → ℝ}

open Passage


variable {N : ℕ → ℕ}

variable {Q : ℕ → Profile} {y' u' j' d : ℕ → ℝ} {U V K θ θ' L L' : ℝ}
def SameSeed (p q : Profile) (x y : ℝ) :=
  p.a=q.a ∧ p.b=q.b ∧ jet p x=jet q y

theorem initial (P : ℕ → Profile) (y u : ℕ → ℝ) (n : ℕ) :
    (family P y 1 u).initial n=jet (P n) (y n) := by
  change (leg _ _ _).jet 0=_
  obtain ⟨a,b,c,d⟩ := origin (P n) (y n) (e:=1) (by norm_num)
  simp [Leg.jet,a,b,c,d,jet_eq]

theorem SameSeed.translated {p q : Profile} {x y : ℝ} (h : SameSeed p q x y) (s : ℝ) :
    jet p (x+s)=jet q (y+s) := by
  rw [shift (jet_solves p),shift (jet_solves q),h.1,h.2.1,h.2.2]

theorem select_sheets (g : Vanishing P) (m : ∀ᶠ n in atTop, (P n).a^2+(P n).b^2=1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y σ τ, ∀ q, 0<q → q<ρ → ∃ u j N,
      Sheet (P ∘ φ) y u j σ τ q N := by
  obtain ⟨φ,h,Y,W,y,f,r,v,w,σ,τ,k⟩ := both g
  refine ⟨_,h,y,σ,τ,fun q a b => ?_⟩
  obtain ⟨u,j,c⟩ := k.sections a b
  exact ⟨u,j,labels (P ∘ φ) u j,⟨Y,W,f,r,v,w,c⟩,b,h.tendsto_atTop.eventually m,
    Eventually.of_forall fun _ => rfl⟩

def Test (P Q : ℕ → Profile) (y u j y' u' j' : ℕ → ℝ) (σ τ q : ℝ) (N : ℕ → ℕ)
    (d : ℕ → ℝ) (U V K θ θ' L L' : ℝ) :=
  Compare.Contrast d (stars N)
    (family P y 1 u) (family Q y' 1 u') (family P y (-1) j) (family Q y' (-1) j')
    σ τ q (limitB σ τ) U V K θ θ' L L'

theorem Sheet.separate (a : Sheet P y u j σ τ q N) (b : Sheet Q y' u' j' σ τ q N)
    (h : ∀ᶠ n in atTop, ¬SameSeed (P n) (Q n) (y n) (y' n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ d U V K θ θ' L L',
      Test (P ∘ φ) (Q ∘ φ) (y ∘ φ) (u ∘ φ) (j ∘ φ) (y' ∘ φ) (u' ∘ φ) (j' ∘ φ)
        σ τ q (N ∘ φ) d U V K θ θ' L L' := by
  refine a.twins.contrast b.twins ?_
  filter_upwards [h] with n i k
  apply i
  exact ⟨k.1,k.2.1,(initial _ _ _ _).symm.trans (k.2.2.trans (initial _ _ _ _))⟩

end Radial

end

/-! ## Equal physical seeds identify both marked curves up to rotation -/

section
open Excess Spiral
namespace Radial
variable {p q : Profile} {x y s : ℝ} {E : ℂ}

theorem turns (p : Profile) (t : ℝ) : HasDerivAt p.T ((p.c.k t:ℂ)*(Complex.I*p.T t)) t :=
  p.c.lowBendingCurve.tangent_deriv _

theorem generator_ne (p : Profile) : p.D≠0 := by
  intro a
  apply p.ap.ne'
  simpa [Profile.D] using congrArg Complex.re a

theorem reconstruct (p : Profile) (t : ℝ) : p.D*p.X t=loadVector (jet p t)*p.T t := by
  rw [physical_load,mul_assoc,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    tangent_unit,one_pow,Complex.ofReal_one,mul_one]

/-- The rotation identifies both marked parametrizations for all signed times. -/
def Congruent (p q : Profile) (x y : ℝ) :=
  ∃ E : ℂ, ‖E‖=1 ∧ ∀ s, p.X (x+s)=E*q.X (y+s) ∧ p.T (x+s)=E*q.T (y+s)

namespace SameSeed
variable (h : SameSeed p q x y)
include h

theorem curvature (s : ℝ) : p.c.k (x+s)=q.c.k (y+s) :=
  congrFun (h.translated s) 0

theorem frame (s : ℝ) :
    p.T (x+s)=p.T x*conj (q.T y)*q.T (y+s) := by
  let f := fun t => p.T (x+t)*conj (q.T (y+t))
  have d (t : ℝ) : HasDerivAt f 0 t := by
    apply (((turns p _).scomp t ((hasDerivAt_id' t).const_add x)).mul
      ((turns q _).scomp t ((hasDerivAt_id' t).const_add y)).star).congr_deriv
    simp only [one_smul,Complex.star_def,map_mul,Complex.conj_ofReal,Complex.conj_I,
      Function.comp_apply,h.curvature t]
    ring
  have k := ShapeMoments.Shooting.constant_complex d s
  simp only [f,add_zero] at k
  rw [←k,mul_assoc,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    tangent_unit,one_pow,Complex.ofReal_one,mul_one]

theorem congruent : Congruent p q x y := by
  refine ⟨p.T x*conj (q.T y),by rw [norm_mul,RCLike.norm_conj,tangent_unit,tangent_unit,one_mul],
    fun t => ⟨?_,h.frame t⟩⟩
  apply mul_left_cancel₀ (generator_ne p)
  have e : p.D=q.D := by rw [Profile.D,Profile.D,h.1,h.2.1]
  rw [reconstruct,h.translated,h.frame,e,mul_left_comm q.D,reconstruct,mul_left_comm]

end SameSeed
end Radial

end

/-! ## Either exact congruence or a nontrivial four-parameter response -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (endTime density waveHeight)

variable {j : ℕ → ℝ}

open Passage


variable {N : ℕ → ℕ}

variable {Q : ℕ → Profile} {y' u' j' d : ℕ → ℝ} {U V K θ θ' L L' : ℝ}
theorem Sheet.alternative (a : Sheet P y u j σ τ q N) (b : Sheet Q y' u' j' σ τ q N) :
    (∀ᶠ n in atTop, SameSeed (P n) (Q n) (y n) (y' n) ∧
      Congruent (P n) (Q n) (y n) (y' n)) ∨
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ d U V K θ θ' L L',
      Test (P ∘ φ) (Q ∘ φ) (y ∘ φ) (u ∘ φ) (j ∘ φ) (y' ∘ φ) (u' ∘ φ) (j' ∘ φ)
        σ τ q (N ∘ φ) d U V K θ θ' L L') := by
  by_cases h : ∀ᶠ n in atTop, SameSeed (P n) (Q n) (y n) (y' n)
  · exact .inl (h.mono fun _ i => ⟨i,i.congruent⟩)
  rw [not_eventually] at h
  obtain ⟨i,g,l⟩ := extraction_of_frequently_atTop h
  obtain ⟨j,k,d,U,V,K,s,r,t,w,e⟩ :=
    (a.sub g.tendsto_atTop).separate (b.sub g.tendsto_atTop) (Eventually.of_forall l)
  exact .inr ⟨_,g.comp k,d,U,V,K,s,r,t,w,e⟩

end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.SameSeed.translated
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.select_sheets
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Sheet.separate
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.SameSeed.congruent
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.reconstruct
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Sheet.alternative
