import BernoulliFlow.OriginShift

/-! # The true position, tangent and curvature seen from the moving origin -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq)
variable (c : ForwardImmersion) {t : ℝ}

def bend (t x : ℝ) := κ c t (x+offset c t)
def dir (t x : ℝ) := tangent (X c t) (labelAt c t x)
def pos (t x : ℝ) := (rad c t)⁻¹ • X c t (labelAt c t x)

theorem dir_unit (t x : ℝ) : ‖dir c t x‖=1 := tangent_unit (reg c t) _

theorem pos_space (t x : ℝ) : HasDerivAt (pos c t) (dir c t x) x := by
  let g := slice c t
  have p := g.closedFrenetCurve.curve_deriv (rad c t*(x+offset c t))
  apply (((p.scomp x (((hasDerivAt_id' x).add_const (offset c t)).const_mul (rad c t)))).const_smul
    (rad c t)⁻¹).congr_deriv
  rw [mul_one,smul_smul,inv_mul_cancel₀ (rp c t).ne',one_smul]
  exact (g.unitSpeedPosition_hasDerivAt _).deriv

theorem dir_space (t x : ℝ) :
    HasDerivAt (dir c t) ((bend c t x:ℂ)*(Complex.I*dir c t x)) x := by
  let g := slice c t
  have p := g.closedFrenetCurve.tangent_deriv (rad c t*(x+offset c t))
  have i : (fun y => g.closedFrenetCurve.tangent (rad c t*(y+offset c t)))=dir c t := by
    funext y;exact (g.unitSpeedPosition_hasDerivAt _).deriv
  rw [←i]
  apply (p.scomp x (((hasDerivAt_id' x).add_const (offset c t)).const_mul (rad c t))).congr_deriv
  rw [bend,κ,g.closedFrenetCurve_curvature,mul_one,Complex.real_smul,Complex.ofReal_mul]
  change _=((rad c t:ℂ)*(curvature g.position
    (g.arclengthInverse (rad c t*(x+offset c t))):ℂ))*(Complex.I*_ )
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : (ℝ → ℂ) → ℝ → E}

theorem along_d (hf : c.IsNormalFEF) (ht : 0<t) (x : ℝ)
    (h : ContDiffOn ℝ ∞ (fun z : ℝ×ℝ => P (c.position z.1) z.2) domain)
    {a : E} (p : HasDerivAt (fun s => P (c.position s) (labelAt c t x)) a t) :
    HasDerivAt (fun s => P (X c s) (labelAt c s x))
      (a+(clockRate c t*V c t (x+offset c t)*rad c t) •
        arcDerivative (X c t) (P (X c t)) (labelAt c t x)) t := by
  have d := (h.contDiffAt (interior_mem ht (labelAt c t x))).differentiableAt (by simp)
  have dx : DifferentiableAt ℝ (P (c.position t)) (labelAt c t x) :=
    d.comp (labelAt c t x) ((hasDerivAt_const _ t).prodMk (hasDerivAt_id' _)).differentiableAt
  have u := material_chain (f:=fun s => P (c.position s)) (u:=fun s => labelAt c s x)
    d p dx.hasDerivAt (moving c hf ht x)
  apply HasDerivAt.congr_of_eventuallyEq _ (show
    (fun s => P (X c s) (labelAt c s x)) =ᶠ[𝓝 t] (fun s => P (c.position s) (labelAt c s x)) by
      filter_upwards [lt_mem_nhds ht] with s hs;rw [X_eq c hs.le])
  apply u.congr_deriv
  rw [arcDerivative,smul_smul,div_eq_mul_inv,speedX,X_eq c ht.le]
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.pos_space
#print axioms BernoulliFlow.Evolution.dir_space
#print axioms BernoulliFlow.Evolution.along_d
