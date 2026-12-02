import SolitonClassification.ContinuationFullDisk
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter Function Metric
open scoped Topology
namespace ClosedSimilarity.CurvatureContinuation
open MeromorphicCurvature RamifiedBounded

def turn : ℂ := 2*Real.pi*I

def windingValue {E:Type*} (q:ℕ) (L:ℂ→E) (w:ℂ) := L (q*Complex.log w)

theorem windingValue_exp {E:Type*} {q:ℕ} {L:ℂ→E} (period:Periodic L (q*turn)) (z:ℂ) :
    windingValue q L (Complex.exp z)=L (q*z) := by
  obtain ⟨n,eq⟩ := Complex.exp_eq_exp_iff_exists_int.mp (Complex.exp_log (Complex.exp_ne_zero z))
  dsimp only [windingValue]
  rw [eq,show (q:ℂ)*(z+n*(2*Real.pi*I))=q*z+n*(q*turn) by unfold turn;ring]
  exact (period.int_mul n) _

theorem windingValue_continuous {E:Type*} [TopologicalSpace E] {q:ℕ} {L:ℂ→E}
    (period:Periodic L (q*turn)) {w:ℂ} (nw:w≠0) (cont:ContinuousAt L (q*Complex.log w)) :
    ContinuousAt (windingValue q L) w := by
  have opened : map Complex.exp (𝓝 (Complex.log w))=𝓝 w := by
    simpa only [Complex.exp_log nw] using (Complex.hasStrictDerivAt_exp (Complex.log w)).map_nhds_eq
      (Complex.exp_ne_zero (Complex.log w))
  change Tendsto (windingValue q L) (𝓝 w) (𝓝 (L (q*Complex.log w)))
  rw [←opened,tendsto_map'_iff]
  have e : (windingValue q L) ∘ Complex.exp=(fun z:ℂ=>L (q*z)) := funext (windingValue_exp period)
  rw [e]
  exact (cont.comp (f:=fun z:ℂ=>(q:ℂ)*z) (by fun_prop)).tendsto

theorem windingValue_anchor {E:Type*} {q:ℕ} (hq:0<q) {L:ℂ→E} (period:Periodic L (q*turn)) (z:ℂ) :
    windingValue q L (Complex.exp (z/q))=L z := by
  rw [windingValue_exp period]
  congr 1
  field_simp [(Nat.cast_ne_zero.mpr hq.ne' : (q:ℂ)≠0)]

/-- A periodic lift on the logarithmic half-plane induces the physical
finite power chart; no global analytic determination of logarithm is used. -/
def logSheet {A:GermFamily} {a b:ℝ} {x:ℂ} {R:ℝ} (hR:0<R)
    {E:Type*} [TopologicalSpace E] (p:E→ℂ) (value:E→ℂ)
    (localChart:∀e:E,∃g:ℂ→ℂ,A.admits (p e) g ∧
      (value=ᶠ[𝓝 e] fun h=>g (p h)) ∧ ordinaryResidual a b g=ᶠ[𝓝[≠] (p e)] fun _=>0)
    (q:ℕ) (hq:0<q) (L:ℂ→E) (cont:∀z:ℂ,‖Complex.exp z‖<R → ContinuousAt L z)
    (over:∀z:ℂ,‖Complex.exp z‖<R → p (L z)=x+Complex.exp z)
    (period:Periodic L (q*turn)) : PowerSheet A a b x R where
  q:=q
  qpos:=hq
  r:=R^((q:ℝ)⁻¹)
  rpos:=Real.rpow_pos_of_pos hR _
  radius:=Real.rpow_inv_natCast_pow hR.le hq.ne'
  value:=fun w=>value (windingValue q L w)
  ordinary w nw small := by
    have usable {v:ℂ} (nv:v≠0) (sv:‖v‖<R^((q:ℝ)⁻¹)) : ‖Complex.exp (q*Complex.log v)‖<R := by
      rw [Complex.exp_nat_mul,Complex.exp_log nv,norm_pow,←Real.rpow_inv_natCast_pow hR.le hq.ne']
      exact pow_lt_pow_left₀ sv (norm_nonneg _) hq.ne'
    have proj {v:ℂ} (nv:v≠0) (sv:‖v‖<R^((q:ℝ)⁻¹)) : p (windingValue q L v)=x+v^q := by
      simpa only [windingValue,Complex.exp_nat_mul,Complex.exp_log nv] using over _ (usable nv sv)
    obtain ⟨g,ag,chart,law⟩ := localChart (windingValue q L w)
    rw [proj nw small] at ag law
    refine ⟨g,ag,?_,law⟩
    have tr:=windingValue_continuous period nw (cont _ (usable nw small))
    filter_upwards [tr.tendsto.eventually chart,eventually_ne_nhds nw,
      continuous_norm.continuousAt.eventually_lt_const small] with v ev nv sv
    simpa only [proj nv sv] using ev

#print axioms logSheet
end ClosedSimilarity.CurvatureContinuation
