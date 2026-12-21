import Migration.Carrier.WeightSmooth

/-! # A single smooth linear map accounts for both changes of normalization -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}

def adjust (Y : ℝ → ℝ → ℂ) (p : CellPoint) (b : Fields) :=
  (sample Y p).invGap p.1 * jac p.2.1 (expanded Y p) b -
    3 * profile Y p * (b.1 / factor Y p).re

def adjustment (Y : ℝ → ℝ → ℂ) (p : CellPoint) := fderiv ℝ (adjust Y p) 0

theorem adjust_smul (Y : ℝ → ℝ → ℂ) (p : CellPoint) (s : ℝ) (b : Fields) :
    adjust Y p (s • b) = s • adjust Y p b := by
  rw [adjust,adjust,map_smul,Prod.smul_fst,smul_div_assoc,Complex.smul_re,smul_eq_mul,
    smul_eq_mul,smul_eq_mul]
  ring

theorem adjust_repeat (r : Cyclic Y) (e : ℝ) :
    Repeats (fun q => adjustment Y (e,q)) := by
  have t (a x b : ℝ) : adjust Y (e,x+2*π,a,b) = adjust Y (e,x,a,b) := by
    funext v
    simp only [adjust,expanded,profile,factor,sample_fast Y e a b x,jac_period x,
      Scale.coefficient,Scale.remainder,Scale.tailTerm,transverse,T_period x,k_period x]
  have s (a x b : ℝ) : adjust Y (e,x,a,b+2*π) = adjust Y (e,x,a,b) := by
    funext v
    simp only [adjust,expanded,profile,factor,r.sample_slow e x a b]
  exact ⟨fun a b x => congrArg (fun f => fderiv ℝ f 0) (t a x b),
    fun x a b => congrArg (fun f => fderiv ℝ f 0) (s a x b)⟩

variable (h : Control Y J δ) (r : Cyclic Y) {p : CellPoint}
include h r

theorem Control.adjust_smooth (hp : p ∈ region J δ) :
    ContDiffAt ℝ ∞ (Function.uncurry (adjust Y)) (p,0) := by
  obtain ⟨_,m⟩ := h.expansion r
  have z : ContDiffAt ℝ ∞ Prod.fst (p,(0:Fields)) := contDiffAt_fst
  have b : ContDiffAt ℝ ∞ Prod.snd (p,(0:Fields)) := contDiffAt_snd
  have d := h.base.sample_smooth (p := p) hp.2
  have v := h.full r hp
  have u := h.base.regular _ hp.2 p.2.2.2
  have w := (d.invGap contDiffAt_fst u v).comp _ z
  have j := ((m p hp).2.1.comp _ z).clm_apply b
  have l := (h.base.profile_smooth hp.2 v).comp _ z
  have f := (h.base.factor_smooth (p := p) hp.2).comp _ z
  exact (w.mul j).sub ((contDiffAt_const.mul l).mul (realC (divC b.fst f v)))

theorem Control.adjustment (c : IsCompact J) : Coefficient J δ (Modulation.adjustment Y) :=
  coefficient_mk c (fun _ hp => differential_smooth (h.adjust_smooth r hp)) (adjust_repeat r)

theorem Control.adjust_apply (hp : p ∈ region J δ) (b : Fields) :
    Modulation.adjustment Y p b = adjust Y p b :=
  section_linear (h.adjust_smooth r hp) (adjust_smul Y p) b

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.adjust_smul
#print axioms MigrationGeometry.Carrier.Modulation.Control.adjust_smooth
#print axioms MigrationGeometry.Carrier.Modulation.Control.adjustment
#print axioms MigrationGeometry.Carrier.Modulation.Control.adjust_apply
