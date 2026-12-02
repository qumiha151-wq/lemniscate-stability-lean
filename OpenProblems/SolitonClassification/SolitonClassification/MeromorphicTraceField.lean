import SolitonClassification.ContinuationRealTrace
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Analysis.Meromorphic.IsolatedZeros

noncomputable section
open Complex Set Filter
open scoped Topology
namespace ClosedSimilarity.AlgebraicContinuation
open CurvatureContinuation

/-- Meromorphic representatives may take arbitrary values at their isolated exceptional points. -/
def representatives : Subring (ℂ → ℂ) where
  carrier := {f | MeromorphicOn f univ}
  zero_mem' := fun _ _ => analyticAt_const.meromorphicAt
  one_mem' := fun _ _ => analyticAt_const.meromorphicAt
  add_mem' hf hg := fun z hz => (hf z hz).add (hg z hz)
  neg_mem' hf := fun z hz => (hf z hz).neg
  mul_mem' hf hg := fun z hz => (hf z hz).mul (hg z hz)

abbrev Rep := ↥representatives
abbrev Ultra (u : Ultrafilter ℝ) := Germ (u : Filter ℝ) ℂ

def trace (u : Ultrafilter ℝ) : Rep →+* Ultra u where
  toFun f := Germ.ofFun (fun t:ℝ => f.1 t)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The image of all meromorphic representatives in the real ultrafilter germ field. -/
def coeffField (u : Ultrafilter ℝ) : Subfield (Ultra u) where
  toSubring := (trace u).range
  inv_mem' := by
    rintro _ ⟨f,rfl⟩
    exact ⟨⟨f.1⁻¹,fun z hz => (f.2 z hz).inv⟩,rfl⟩

def coeff (u : Ultrafilter ℝ) : Rep →+* coeffField u :=
  (trace u).codRestrict (coeffField u).toSubring fun f => ⟨f,rfl⟩

theorem coeff_surj (u : Ultrafilter ℝ) : Function.Surjective (coeff u) := by
  rintro ⟨x,f,hf⟩
  exact ⟨f,Subtype.ext hf⟩

def evalRep (z:ℂ) : Rep →+* ℂ where
  toFun f := f.1 z
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Meromorphic equality on a real ultrafilter tending puncturedly to one point
propagates to a punctured neighborhood of every complex point. -/
theorem germ_equal_punctured (u : Ultrafilter ℝ) {s:ℝ} (lim:(u:Filter ℝ) ≤ 𝓝[≠] s)
    {f g:Rep} (eq:trace u f=trace u g) (z:ℂ) : f.1=ᶠ[𝓝[≠] z] g.1 := by
  have real : ∀ᶠ t:ℝ in (u:Filter ℝ),f.1 t=g.1 t := Germ.coe_eq.mp eq
  have cz := (real_axis_punctured s).mono_left lim
  have near : ∃ᶠ w:ℂ in 𝓝[≠] (s:ℂ),f.1 w=g.1 w := cz.frequently real.frequently
  have hdiff : MeromorphicOn (fun z=>f.1 z-g.1 z) univ := fun x hx => (f.2 x hx).sub (g.2 x hx)
  have atS := ((f.2 _ (mem_univ _)).frequently_eq_iff_eventuallyEq (g.2 _ (mem_univ _))).mp near
  have top : meromorphicOrderAt (fun x=>f.1 x-g.1 x) (s:ℂ)=⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (atS.mono (fun _ e=>sub_eq_zero.mpr e))
  have all : meromorphicOrderAt (fun x=>f.1 x-g.1 x) z=⊤ := by
    by_contra hn
    exact (hdiff.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _) hn) top
  exact (meromorphicOrderAt_eq_top_iff.mp all).mono (fun _ h => sub_eq_zero.mp h)

theorem germ_equal_generic (u : Ultrafilter ℝ) {s:ℝ} (lim:(u:Filter ℝ) ≤ 𝓝[≠] s)
    {f g:Rep} (eq:coeff u f=coeff u g) : f.1=ᶠ[codiscrete ℂ] g.1 := by
  apply mem_codiscreteWithin_iff_forall_mem_nhdsNE.mpr
  intro z _
  simp only [compl_univ,union_empty]
  exact germ_equal_punctured u lim (congrArg Subtype.val eq) z

end ClosedSimilarity.AlgebraicContinuation

