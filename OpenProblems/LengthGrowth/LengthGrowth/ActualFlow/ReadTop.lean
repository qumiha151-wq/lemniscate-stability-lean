import LengthGrowth.ActualFlow.ReadLow
import LengthGrowth.ActualFlow.ReadProduct

/-! Jointly measurable readouts of the top spatial jet and the time component.
Both include the smooth corrections, with only the ambient fields unweighted. -/

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join
open Corrector

set_option maxHeartbeats 750000

def modeTime (R ω C : ℝ) (w v : ℝ → ℝ) (z : Targets) (t x : ℝ) :=
  z.1 * fastTime w R ω t x + (z.2-C*z.1)*timeTerm v R ω t x

variable {a : Profile} {R ω η C K ρ M N : ℝ} {k w v : ℝ → ℝ}

theorem Modes.time_cont (m : Modes R M N ω η w v) (C : ℝ) (z : Targets) :
    Continuous (Function.uncurry (modeTime R ω C w v z)) :=
  (continuous_const.mul (fast_time_cont R ω m.mass.smooth)).add
    (continuous_const.mul (Corrector.time_cont R ω m.normalized.smooth))

theorem Modes.time_deriv (m : Modes R M N ω η w v) (C : ℝ) (z : Targets) (t x : ℝ) :
    HasDerivAt (fun r => modeJet R ω C w v z 0 r x) (modeTime R ω C w v z t x) t := by
  have df : Differentiable ℝ (fun r => Corrector.fast w R ω r x) := by
    have h := m.mass.smooth.differentiable (by norm_num)
    unfold Corrector.fast
    fun_prop
  have ds := (transported_time v m.normalized.smooth R ω t x).differentiableAt
  simp only [modeJet,fastSpace,spaceTerm,iteratedDeriv_zero]
  exact ((df t).hasDerivAt.const_mul z.1).add (ds.hasDerivAt.const_mul (z.2-C*z.1))

private theorem read_weighted (η : ℝ) (G : Forcing) {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Measurable (Function.uncurry (fun t x => Real.exp (-η*t) * (readProduct G t x).re + f t x)) :=
  (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable).mul
    (Complex.continuous_re.measurable.comp (readProduct_meas G))).add hf.measurable

namespace Response
variable (P : Response a R η C K ρ k w v)

def fourth (g : Forcing) (t x : ℝ) :=
  Real.exp (-η*t) * (readProduct ((P.Y g).1 4) t x).re + modeJet R a.w C w v (P.z g) 4 t x

def dot (g : Forcing) (t x : ℝ) :=
  Real.exp (-η*t) * (readProduct ((P.Y g).2) t x).re + modeTime R a.w C w v (P.z g) t x

theorem fourth_meas (m : Modes R M N a.w η w v) (g : Forcing) :
    Measurable (Function.uncurry (P.fourth g)) :=
  read_weighted η ((P.Y g).1 4) (m.mode_cont C (P.z g) 4 le_rfl)

theorem dot_meas (m : Modes R M N a.w η w v) (g : Forcing) :
    Measurable (Function.uncurry (P.dot g)) :=
  read_weighted η (P.Y g).2 (m.time_cont C (P.z g))

theorem fourth_ae (g : Forcing) (t : ℝ) :
    ∀ᵐ x ∂half, P.fourth g t x = Real.exp (-η*t) * (((P.Y g).1 4) t x).re +
      modeJet R a.w C w v (P.z g) 4 t x := by
  filter_upwards [readProduct_slice ((P.Y g).1 4) t] with x hx
  rw [fourth,hx]

theorem dot_ae (g : Forcing) (t : ℝ) :
    ∀ᵐ x ∂half, P.dot g t x = Real.exp (-η*t) * ((P.Y g).2 t x).re +
      modeTime R a.w C w v (P.z g) t x := by
  filter_upwards [readProduct_slice (P.Y g).2 t] with x hx
  rw [dot,hx]

end Response
end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Modes.time_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.Modes.time_deriv
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.fourth_meas
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.dot_meas
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.fourth_ae
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.dot_ae
