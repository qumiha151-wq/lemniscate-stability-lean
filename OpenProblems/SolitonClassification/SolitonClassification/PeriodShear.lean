import SolitonClassification.ShearReturn

noncomputable section
open Filter Topology
namespace ClosedSimilarity.SlowStress

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a family returns at a differentiable period p and the map at the
central time preserves p, the displacement derivative squares to zero. The
period need not be least. Only local identities are required. -/
theorem period_shear (Φ : E × ℝ → E) (p : E → ℝ) (z : E)
    (hp : DifferentiableAt ℝ p z)
    (hΦ : DifferentiableAt ℝ Φ (z,p z))
    (returns : ∀ᶠ x in 𝓝 z, Φ (x,p x) = x)
    (preserves : ∀ᶠ x in 𝓝 z, p (Φ (x,p z)) = p x) :
    let N := fderiv ℝ (fun x => Φ (x,p z)) z - ContinuousLinearMap.id ℝ E
    ∀ v, N (N v) = 0 := by
  let A := fderiv ℝ Φ (z,p z)
  let D := fderiv ℝ p z
  let L := fderiv ℝ (fun x => Φ (x,p z)) z
  have idd := hasFDerivAt_id (𝕜:=ℝ) z
  have h1 := hΦ.hasFDerivAt.comp z (idd.prodMk hp.hasFDerivAt)
  have h2 := hΦ.hasFDerivAt.comp z (idd.prodMk (hasFDerivAt_const (𝕜:=ℝ) (p z) z))
  have a (v : E) : A (v,D v) = v := by
    have he : id =ᶠ[𝓝 z] Φ ∘ (fun x => (x,p x)) := returns.mono (fun _ h => h.symm)
    have e := (h1.congr_of_eventuallyEq he).unique idd
    exact DFunLike.congr_fun e v
  have b (v : E) : A (v,0) = L v := by
    have e := h2.fderiv
    exact DFunLike.congr_fun e.symm v
  have hL : HasFDerivAt (fun x => Φ (x,p z)) L z := h2.differentiableAt.hasFDerivAt
  have h3 : HasFDerivAt p D (Φ (z,p z)) := by
    rw [returns.self_of_nhds]
    exact hp.hasFDerivAt
  have inv (v : E) : D (L v) = D v := by
    have h4 := h3.comp z hL
    have eq : p =ᶠ[𝓝 z] p ∘ (fun x => Φ (x,p z)) := preserves.mono (fun _ h => h.symm)
    exact DFunLike.congr_fun ((h4.congr_of_eventuallyEq eq).unique hp.hasFDerivAt) v
  intro N v
  change L (L v - v) - (L v - v) = 0
  have e := a (L v - v)
  rw [map_sub,inv,sub_self,b] at e
  exact sub_eq_zero.mpr e

/-- A finite cycle of nearby maps collapses to a single point when the
reference family has a differentiable local period. -/
theorem period_cycle {d : ℕ} (hd : 0 < d) (Φ : E × ℝ → E) (p : E → ℝ) (z : E)
    (hp : DifferentiableAt ℝ p z)
    (hΦ : DifferentiableAt ℝ Φ (z,p z))
    (returns : ∀ᶠ x in 𝓝 z, Φ (x,p x) = x)
    (preserves : ∀ᶠ x in 𝓝 z, p (Φ (x,p z)) = p x)
    (u : ℕ → E) (hu : Function.Periodic u d)
    {S : Set E} (hs : Convex ℝ S) (inside : ∀ i, u i ∈ S)
    (F : E → E) (df : ∀ x ∈ S, DifferentiableAt ℝ F x)
    {η : ℝ} (he : 0 ≤ η)
    (gap : (d:ℝ)*(1+d*‖fderiv ℝ (fun x => Φ (x,p z)) z - ContinuousLinearMap.id ℝ E‖)*η < 1)
    (near : ∀ x ∈ S, ‖fderiv ℝ F x - fderiv ℝ (fun y => Φ (y,p z)) z‖ ≤ η)
    (orbit : ∀ i, u (i+1) = F (u i)) : ∀ i, u (i+1) = u i := by
  refine shear_cycle hd u hu _ (period_shear Φ p z hp hΦ returns preserves) he gap
    hs inside F df ?_ orbit
  intro x hx
  rw [sub_sub_sub_cancel_right]
  exact near x hx

end ClosedSimilarity.SlowStress
#print axioms ClosedSimilarity.SlowStress.period_shear
