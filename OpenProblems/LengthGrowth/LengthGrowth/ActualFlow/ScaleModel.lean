import LengthGrowth.ActualFlow.GateShift

/-! The reference operator in real scalar coordinates. For a classical
slice this is exactly the operator used by the moving weak inverse. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Matching Quarter

def referenceOp (a : Profile) (L : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  farOperator a.w v x + core L x * (linearized a.k v x - farOperator a.w v x)

def embeddedJet (v : ℝ → ℝ) (i : Fin 5) (x : ℝ) : ℂ :=
  ↑(iteratedDeriv i.val v x)

theorem kernel_embed (K v : ℝ → ℝ) (x : ℝ) :
    (∫ r, (integralKernel K (x,r) : ℂ) * (v r : ℂ) ∂half) =
    ((∫ r, integralKernel K (x,r) * v r : ℝ) : ℂ) := by
  have hh : half = volume.restrict (Ioi (0:ℝ)) := rfl
  rw [hh,← integral_indicator measurableSet_Ioi,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : r ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem hr,Complex.ofReal_mul]
  · have hw : (x,r) ∉ wedge := fun h => hr h.1
    rw [indicator_of_notMem hr,integralKernel,triangle,indicator_of_notMem hw,
      zero_mul,Complex.ofReal_zero]

theorem embedded_defect {a : Profile} (h : Matching.Front a) (v : ℝ → ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    pointDefect a (embeddedJet v) x =
      ((linearized a.k v x - farOperator a.w v x : ℝ) : ℂ) := by
  rw [h.localized.formula v x hx,pointDefect]
  simp only [embeddedJet, Fin.isValue, Fin.val_zero, Fin.val_one,
    show (2 : Fin 5).val = 2 by rfl, iteratedDeriv_zero, iteratedDeriv_succ,
    kernel_embed, Complex.ofReal_add, Complex.ofReal_mul]

theorem embedded_far (a : Profile) (v : ℝ → ℝ) (x : ℝ) :
    applyJet (-a.w) (fun i => embeddedJet v i x) = (farOperator a.w v x : ℂ) := by
  simp only [applyJet,embeddedJet,farOperator,Fin.val_zero,Fin.val_one,
    show (2 : Fin 5).val = 2 by rfl, show (4 : Fin 5).val = 4 by rfl,
    iteratedDeriv_succ,iteratedDeriv_zero]
  push_cast
  ring

theorem form_reference {a : Profile} (h : Matching.Front a) (R t : ℝ) (v q : ℝ → ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    (form a R t (embeddedJet v) (fun y => (q y : ℂ)) x).re =
      q x - referenceOp a (lengthAt R a.w t) v x := by
  rw [form,embedded_far,embedded_defect h v hx,referenceOp]
  norm_cast


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.form_reference
