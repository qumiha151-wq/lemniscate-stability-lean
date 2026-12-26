import SolitonClassification.NearMinimum.IntrinsicLabel

/-! # Representatives of both parities and identification up to reflection -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f z₀ : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}
variable {z : Profile} {δ r l y₀ s' t' : ℝ} {m : ℕ}
open Intrinsic ShapeMoments.Shooting
namespace Families
variable (g : Families) (i : σ^2=1)
def terminal (n : ℕ) : ℝ := if Even n then -1 else 1

theorem terminal_fits (n : ℕ) : Fits 1 (terminal n) n := by
  unfold Fits terminal
  by_cases h : Even n
  · rw [if_pos h,neg_neg];exact iff_of_true h rfl
  rw [if_neg h];exact iff_of_false h (by norm_num)

def representative (n : ℕ) := g.model (one_pow 2) (terminal n) n

theorem representative_unit (n : ℕ) :
    (g.representative n).a^2+(g.representative n).b^2=1 := g.unit _ _ _

theorem representative_high : Tendsto (fun n => (g.representative n).A) atTop atTop := by
  apply tendsto_atTop.2
  intro x
  filter_upwards [(g.high (one_pow 2) (-1)).eventually (eventually_ge_atTop x),
    (g.high (one_pow 2) 1).eventually (eventually_ge_atTop x)] with n a b
  unfold representative terminal
  split <;> assumption

theorem representative_sharp :
    Tendsto (fun n => Excess.ratio (g.representative n)) atTop (𝓝 logCoefficient) := by
  intro s w
  change ∀ᶠ n in atTop, Excess.ratio (g.representative n)∈s
  have m : ∀ᶠ t in 𝓝 logCoefficient, t∈s := w
  filter_upwards [(g.sharp (one_pow 2) (-1)).eventually m,
    (g.sharp (one_pow 2) 1).eventually m] with n a b
  unfold representative terminal
  split <;> assumption

theorem representative_vanishing : Vanishing g.representative :=
  vanishing_of_ratio g.representative_high g.representative_sharp

theorem realize :
    ∀ᶠ n in atTop, Code (g.representative n) g.height 1 (terminal n) n ∧
      Geometry (g.representative n) 1 (terminal n) n ∧ Ready (g.representative n) := by
  have v : (-1:ℝ)^2=1 := by norm_num
  filter_upwards [g.code (one_pow 2) v,g.code (one_pow 2) (one_pow 2),
    g.geometry (one_pow 2) v,g.geometry (one_pow 2) (one_pow 2),
    Intrinsic.unique g.representative_vanishing] with n a b c d u
  have f := terminal_fits n
  have t : Code (g.representative n) g.height 1 (terminal n) n ∧
      Geometry (g.representative n) 1 (terminal n) n := by
    unfold representative
    unfold terminal at f ⊢
    by_cases h : Even n
    · rw [if_pos h] at f ⊢
      exact ⟨a f,c f⟩
    rw [if_neg h] at f ⊢
    exact ⟨b f,d f⟩
  exact ⟨t.1,t.2,t.2.unit,t.2.least,u t.2.unit⟩

end Families
end Radial

end

/-! ## Map the positive representative to either signed choice -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f z₀ : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}
variable {z : Profile} {δ r l y₀ s' t' : ℝ} {m : ℕ}
open Intrinsic ShapeMoments.Shooting
namespace Families
variable (g : Families) (i : σ^2=1)
theorem sign_map (j : τ^2=1) (f : Fits σ τ n) (s : ℝ) :
    (g.model i τ n).X s=(if σ=1 then (g.representative n).X s
      else conj ((g.representative n).X s)) := by
  unfold representative terminal
  by_cases a : σ=τ
  · subst τ
    have l : ¬Even n := fun h => by
      have b := f.mp h
      rcases sq_eq_one_iff.mp i with e|e <;> norm_num [e] at b
    rw [if_neg l,g.model_odd,g.model_odd]
    rcases sq_eq_one_iff.mp i with rfl|rfl
    · rw [if_pos rfl]
    rw [if_neg (by norm_num : (-1:ℝ)≠1)]
    exact Spiral.opposite _ _
  have k := f.mpr (by rw [signs i j a,neg_neg])
  rw [if_pos k,g.model_even i a,g.model_even (one_pow 2) (by norm_num),
    Mirror.imaging,Mirror.imaging,if_pos (by rfl : (1:ℝ)=1)]

theorem class_map (j : τ^2=1) (f : Fits σ τ n)
    (a : SamePeriod p (g.model i τ n)) : Similar (g.representative n) p := by
  obtain ⟨_,x,y,_,E,h,b⟩ := a
  let j₀ : Bool := if σ=1 then false else true
  have v (t : ℝ) : p.X (x+t)=sim j₀ E 0 ((g.representative n).X (y+t)) := by
    rw [(b t).1,g.sign_map i j f]
    by_cases r : σ=1 <;> simp [j₀,r,sim,mirror]
  refine ⟨j₀,E,0,norm_ne_zero_iff.mp (h.trans_ne one_ne_zero),?_⟩
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨_,⟨y+(t-x),rfl⟩,?_⟩
    rw [←v,add_sub_cancel]
  rintro ⟨_,⟨t,rfl⟩,rfl⟩
  refine ⟨x+(t-y),?_⟩
  rw [v,add_sub_cancel]

end Families
end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Families.representative_sharp
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Families.representative_vanishing
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Families.realize
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Families.sign_map
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Families.class_map
