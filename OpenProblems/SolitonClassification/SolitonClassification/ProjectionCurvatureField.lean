import SolitonClassification.ProjectionAlgebraicGerms
import SolitonClassification.ProjectionPhysicalAnalytic

noncomputable section
open Complex Set Filter
open scoped Topology
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open AlgebraicContinuation

/-- The algebraic germs of one projected velocity and its derivative recover
the algebraicity of curvature on the original physical immersion. -/
theorem curvature_field_of_projection (c : ClosedUnitFrenetCurve) (u v : ℝ)
    (direction : 0 < u^2+v^2) (U : Ultrafilter ℝ) {t : ℝ} (lim : (U:Filter ℝ) ≤ 𝓝[≠] t)
    (an : ∀x, AnalyticAt ℝ (fun s : ℝ => (↑(u*c.tx s+v*c.ty s):ℂ)) x)
    (hV : IsAlgebraic (coeffField U) (Germ.ofFun (fun s : ℝ => (↑(u*c.tx s+v*c.ty s):ℂ)) : Ultra U))
    (hA : IsAlgebraic (coeffField U) (Germ.ofFun (deriv (fun s : ℝ => (↑(u*c.tx s+v*c.ty s):ℂ))) : Ultra U)) :
    AlgebraicTrace c.k := by
  let V := fun s => u*c.tx s + v*c.ty s
  let N := fun s => -u*c.ty s + v*c.tx s
  let G := fun s => u*c.x s + v*c.y s
  have dG (s : ℝ) : HasDerivAt G (V s) s := ((c.dx s).const_mul u).add ((c.dy s).const_mul v)
  have per : G 0 = G c.period := by
    dsimp [G]
    simpa only [zero_add] using congrArg₂ (fun x y : ℝ => u*x+v*y)
      (c.periodic_x 0).symm (c.periodic_y 0).symm
  obtain ⟨z,_,van⟩ := exists_hasDerivAt_eq_zero c.period_pos
    ((continuous_iff_continuousAt.mpr fun s => (dG s).continuousAt).continuousOn) per (fun s _ => dG s)
  have dv (s : ℝ) : HasDerivAt V (c.k s * N s) s := by
    apply (((c.dtx s).const_mul u).add ((c.dty s).const_mul v)).congr_deriv
    dsimp [N]
    ring
  have pyth (s : ℝ) : V s ^ 2 + N s ^ 2 = u^2 + v^2 := by
    calc V s ^ 2 + N s ^ 2 = (u^2+v^2)*(c.tx s^2+c.ty s^2) := by dsimp [V,N]; ring
         _ = _ := by rw [c.unit,mul_one]
  let M : Rep := ⟨fun _ => (↑(u^2+v^2):ℂ),fun _ _ => analyticAt_const.meromorphicAt⟩
  let C := trace U M
  let W : Ultra U := Germ.ofFun (fun s : ℝ => (V s:ℂ))
  let D : Ultra U := Germ.ofFun (deriv (fun s : ℝ => (V s:ℂ)))
  let K : Ultra U := Germ.ofFun (fun s : ℝ => (c.k s:ℂ))
  have alC : IsAlgebraic (coeffField U) C := isAlgebraic_algebraMap (coeff U M)
  have den : C - W^2 ≠ 0 := by
    intro eq
    let H := fun s : ℝ => ((u^2+v^2:ℝ):ℂ) - (V s:ℂ)^2
    have e : ∀ᶠ s in (U:Filter ℝ), H s = 0 := Germ.coe_eq.mp eq
    have reg : AnalyticOnNhd ℝ H univ := fun s _ => analyticAt_const.sub ((an s).pow 2)
    have glob := reg.eqOn_of_preconnected_of_frequently_eq (fun _ _ => analyticAt_const)
      isPreconnected_univ (mem_univ t) (e.frequently.filter_mono lim)
    have zz : H z = 0 := glob (mem_univ z)
    exact (show (↑(u^2+v^2):ℂ) ≠ 0 from by exact_mod_cast direction.ne') (by simpa [H,van] using zz)
  have sqid : K^2 * (C - W^2) = D^2 := by
    apply Germ.coe_eq.mpr
    apply Eventually.of_forall
    intro s
    change (c.k s:ℂ)^2 * (↑(u^2+v^2) - (V s:ℂ)^2) = (deriv (fun s : ℝ => (V s:ℂ)) s)^2
    rw [(dv s).ofReal_comp.deriv]
    norm_cast
    linear_combination -(c.k s)^2 * pyth s
  apply algebraicTrace_of_field_germ lim c.k
  apply IsAlgebraic.of_pow (n:=2) (by decide)
  change IsAlgebraic (coeffField U) (K^2)
  rw [(eq_div_iff den).mpr sqid,div_eq_mul_inv]
  exact ((hA.isIntegral.pow 2).mul ((alC.isIntegral.sub (hV.isIntegral.pow 2)).inv)).isAlgebraic

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.curvature_field_of_projection
