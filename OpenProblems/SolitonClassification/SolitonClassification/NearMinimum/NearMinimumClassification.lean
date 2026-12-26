import SolitonClassification.NearMinimum.UnsignedRepresentative

/-! # Classification of near-minimum normalized periods -/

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
def Labeled (N : ℕ) (p : Profile) (n : ℕ) :=
  N≤n ∧ Similar (g.representative n) p

def Listed (N : ℕ) (p : Profile) :=
  g.Classified N p ∧ Ready p ∧ ∃! n, g.Labeled N p n

def Catalog (N : ℕ) := ∀ n, N≤n →
  Code (g.representative n) g.height 1 (terminal n) n ∧
  Geometry (g.representative n) 1 (terminal n) n ∧ Ready (g.representative n)

theorem list {N : ℕ} (a : g.Catalog N) (v : Ready p) (k : g.Classified N p) :
    g.Listed N p := by
  refine ⟨k,v,?_⟩
  obtain ⟨σ,τ,i,j,n,t,f,c,_,_,d⟩ := k
  refine ⟨n,⟨t,g.class_map i j f d⟩,?_⟩
  intro m b
  obtain ⟨k,_,u⟩ := a m b.1
  exact Intrinsic.invariant u v k c b.2

theorem sequence {N : ℕ} (a : g.Catalog N) (h : Vanishing P) :
    ∀ᶠ n in atTop, (P n).a^2+(P n).b^2=1 → g.Listed N (P n) := by
  filter_upwards [Intrinsic.unique h,h.critical.primitive,g.classification h N] with n i j k u
  exact g.list a ⟨u,j,i u⟩ (k u)

theorem uniform_list {N : ℕ} (a : g.Catalog N) :
    ∃ η>0, ∃ R, ∀ p : Profile, R≤p.A → p.c.period-minLength*p.A≤η →
      p.a^2+p.b^2=1 → g.Listed N p :=
  small_excess (Q:=fun p => p.a^2+p.b^2=1 → g.Listed N p) (fun _ h => g.sequence a h)

end Families
end Radial

end

/-! ## Classification by odd and even wave counts in a fixed excess window -/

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
/-- Two families, distinguished by parity. Each large label is realized and
every sufficiently large normalized period in the excess window has a
unique label up to planar similarities. In the signed frame the conclusion
also identifies the generator, the period and the parametrized curve. -/
structure Classification (N : ℕ) (η R : ℝ) : Prop where
  positive : 0<η
  catalog : g.Catalog N
  vanishing : Vanishing g.representative
  sharp : Tendsto (fun n => Excess.ratio (g.representative n)) atTop (𝓝 logCoefficient)
  sequence : ∀ P, Vanishing P → ∀ᶠ n in atTop, (P n).a^2+(P n).b^2=1 → g.Listed N (P n)
  window : ∀ p : Profile, R≤p.A → p.c.period-minLength*p.A≤η →
    p.a^2+p.b^2=1 → g.Listed N p

end Families

theorem near_minimum_classification :
    ∃ (g : Families) (N : ℕ) (η R : ℝ), g.Classification N η R := by
  obtain ⟨g⟩ := families
  obtain ⟨N,a⟩ := eventually_atTop.1 g.realize
  obtain ⟨η,i,R,h⟩ := g.uniform_list a
  exact ⟨g,N,η,R,i,a,g.representative_vanishing,g.representative_sharp,fun _ => g.sequence a,h⟩

end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Families.list
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Families.sequence
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Families.uniform_list
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.near_minimum_classification
