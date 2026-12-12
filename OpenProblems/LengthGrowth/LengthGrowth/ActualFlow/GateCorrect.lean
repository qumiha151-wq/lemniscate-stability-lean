import LengthGrowth.ActualFlow.GateCouple
import LengthGrowth.ActualFlow.GateShift

/-! The control variables prescribe the observations exactly while the
modified forcing cancels their full differential residual. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Corrector Matching
variable {a : Profile} {R η H₀ A B C M N : ℝ} {c w v : ℝ → ℝ}

def Controlled (a : Profile) (R η C : ℝ) (w v : ℝ → ℝ) (g : Forcing)
    (Y : Fields) (z : Targets) : Prop :=
  ∀ᵐ t ∂half, ∀ᵐ x ∂half, x < lengthAt R a.w t →
    (form a R t (shiftSpace a R η C w v Y z t)
      (shiftTime a R η C w v Y z t) x).re = (g t x).re

theorem Controller.cancel (P : Controller a R η H₀ A B C c w v)
    (hR : 1 ≤ R) (hω : 0 ≤ a.w) (m : Modes R M N a.w η w v)
    (g f : Forcing) (z : Targets) (he : f + P.F z = g) :
    Controlled a R η C w v g (P.S f) z := by
  have hf : Reads (P.F z) (shiftForce a R η C w v z) := P.force z
  filter_upwards [half_pos,(P.solve f).2.2,hf,Lp.coeFn_add f (P.F z)] with t ht hl hr hs
  filter_upwards [hl,hr,Lp.coeFn_add (f t) (P.F z t)] with x hu hv ha
  intro hx
  have h : (model a R (P.S f) t x).re = (f t x).re := hu hx
  rw [model_shift m.mass m.normalized hR hω η C _ _ _ ht.le,Complex.add_re,h,
    ← he,hs,Pi.add_apply,ha,Pi.add_apply,Complex.add_re,hv]

def Controller.map (P : Controller a R η H₀ A B C c w v) :
    Input →L[ℝ] (Fields × Targets) :=
  ((P.S.comp (ContinuousLinearMap.fst ℝ Forcing Targets)).prod
    (ContinuousLinearMap.snd ℝ Forcing Targets)).comp P.T

def Controller.atTime (P : Controller a R η H₀ A B C c w v) (t : ℝ) :
    Input →L[ℝ] (Fin 3 → H) :=
  (P.U t).comp ((ContinuousLinearMap.fst ℝ Forcing Targets).comp P.T)

def SolvedPair (a : Profile) (R η C : ℝ) (c w v : ℝ → ℝ) (g : Forcing) (h : Targets)
    (Y : Fields) (z : Targets) (U : ℝ → Fin 3 → H) : Prop :=
  Regular R a.w η Y ∧ Continuous U ∧
    (∀ᵐ t ∂half, ∀ i : Fin 3, U t i = Y.1 (Fin.castLE (by decide : 3 ≤ 5) i) t) ∧
    Controlled a R η C w v g Y z ∧ observables R c (startFn R a.w C w v (U 0) z) = h

theorem Controller.joint (P : Controller a R η H₀ A B C c w v)
    (hR : 1 ≤ R) (hω : 0 ≤ a.w) (m : Modes R M N a.w η w v)
    (g : Forcing) (h : Targets) :
    SolvedPair a R η C c w v g h (P.map (g,h)).1 (P.map (g,h)).2
      (fun t => P.atTime t (g,h)) := by
  let f := (P.T (g,h)).1
  exact ⟨(P.solve f).1,(P.trace f).1,(P.trace f).2,
    P.cancel hR hω m g f _ (P.source g h),P.target g h⟩

theorem Controller.estimate (P : Controller a R η H₀ A B C c w v)
    (hR : 1 ≤ R) (hH : 0 < H₀) (hA : 0 ≤ A) (g : Forcing) (h : Targets) (t : ℝ) :
    ‖(P.map (g,h)).1‖ + ‖P.atTime t (g,h)‖ + ‖(P.map (g,h)).2‖ / Real.sqrt R ≤
      (1+2*H₀) * ((2+2*B)*‖g‖ + (2+2*A)*(‖h‖ / Real.sqrt R)) := by
  let f := (P.T (g,h)).1
  let z := (P.T (g,h)).2
  have hn : ‖P.S f‖ ≤ H₀ * ‖f‖ := (P.solve f).2.1.norm
  have hu : ‖P.U t f‖ ≤ H₀ * ‖f‖ := (P.U t).le_of_opNorm_le (P.traceBound t) f
  change ‖P.S f‖ + ‖P.U t f‖ + ‖z‖ / Real.sqrt R ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.scale.uniform hR hA g h) (by positivity))
  change _ ≤ (1+2*H₀) * (‖f‖ + ‖z‖ / Real.sqrt R)
  linarith only [hn,hu,norm_nonneg f,show 0 ≤ H₀ * (‖z‖ / Real.sqrt R) by positivity]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Controller.joint
#print axioms LengthGrowth.RotatingFront.Rows.Join.Controller.estimate
