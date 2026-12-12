import LengthGrowth.ActualFlow.StripIntegral

/-! The primitive part of the tangential velocity has the required
endpoint signs at every order. All statements use only the given
continuous curvature and its slope. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a T : ℝ} {n : ℕ} {i j k m : Bool} {f g : ℝ → ℝ → ℝ}

variable {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {R ω : ℝ} {l : ℝ → ℝ}

namespace UnitFlow

variable (h : UnitFlow R ω l W Q)
include h

def stripDensity (l : ℝ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (t z : ℝ) :=
  ((l t)⁻¹ * W t 1 z)^2 + (1 - (W t 0 z)^4)/2

theorem density_cont :
    Continuous (Function.uncurry (stripDensity l W)) := by
  have hk : Continuous (fun p : ℝ × ℝ => W p.1 0 p.2) := h.weak.c₀
  have hp : Continuous (fun p : ℝ × ℝ => (l p.1)⁻¹ * W p.1 1 p.2) :=
    ((h.length.comp continuous_fst).inv₀ fun p => (zero_lt_one.trans_le (h.lower p.1)).ne').mul
      h.weak.c₁
  unfold Function.uncurry stripDensity
  fun_prop

theorem density_strip (hw : Strip a T n true false (fun t => W t 0))
    (hp : Strip a T n false true (fun t => W t 1)) :
    Strip a T n false false (stripDensity l W) := by
  have hv := hp.scalar (h.length.inv₀ fun t => (zero_lt_one.trans_le (h.lower t)).ne')
  have hc := Strip.constant a T n (continuous_const (y := (1:ℝ)))
  have hd := (hc.sub hw.square.square).scalar (continuous_const (y := (1/2:ℝ)))
  refine (hv.square.add hd).congr ?_
  intro t _ z _
  simp only [Pi.add_apply,Pi.inv_apply,Pi.sub_apply,stripDensity]
  ring

theorem strip_drift (ha : 0 < a)
    (hw : Strip a T n true false (fun t => W t 0))
    (hp : Strip a T n false true (fun t => W t 1)) :
    Strip a T n true true (fun t z =>
      fixedDrift (l t) (W t) z - z * fixedDrift (l t) (W t) 1) := by
  have hx := ((h.density_strip hw hp).primitive h.density_cont).down.scalar h.length
  have hv := hp.scalar (h.length.inv₀ fun t => (zero_lt_one.trans_le (h.lower t)).ne')
  have hd : Strip a T n true true _ := hw.mul hv
  refine (hx.sub hd).congr ?_
  intro t ht z _
  have he := (h.mode_ends (ha.le.trans ht.1)).2
  simp only [Pi.inv_apply,Pi.sub_apply,Pi.mul_apply,stripPrimitive,stripDensity,fixedDrift]
  rw [he]
  ring

theorem strip_terms (ha : 0 < a)
    (hw : Strip a T n true false (fun t => W t 0))
    (hp : Strip a T n false true (fun t => W t 1)) :
    Strip a T n false true (fun t => modeFlux (W t)) ∧
      Strip a T n true false (fun t => modeRest (l t) (W t)) := by
  have hi := h.length.inv₀ fun t => (zero_lt_one.trans_le (h.lower t)).ne'
  have e₁ := ((hw.mul hp.square).scalar ((continuous_const (y := (2:ℝ))).mul (hi.pow 2)))
  have e₂ := ((hw.square.square.mul hw).scalar (continuous_const (y := (1/2:ℝ))))
  have e₃ := hw.scalar (continuous_const (y := (1/2:ℝ)))
  have e₄ := ((h.strip_drift ha hw hp).mul hp).scalar hi
  refine ⟨hw.square.mul hp,(((e₁.sub e₂).add e₃).add e₄).congr ?_⟩
  intro t _ z _
  simp only [Pi.inv_apply,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,modeRest]
  ring

end UnitFlow

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.strip_terms
