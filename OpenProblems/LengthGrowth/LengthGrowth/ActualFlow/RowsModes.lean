import LengthGrowth.ActualFlow.RowsResolvent
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-! Half-line exponential solutions for the fourth-order constant-coefficient pencil. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows

def mode (a : ℂ) (s : ℝ) := Complex.exp (-a * s)

theorem mode_deriv (a : ℂ) (s : ℝ) : HasDerivAt (mode a) (-a * mode a s) s := by
  apply (((hasDerivAt_id' s).ofReal_comp.const_mul (-a)).cexp).congr_deriv
  simp only [Complex.ofReal_one,mul_one]
  exact mul_comm _ _

theorem mode_continuous (a : ℂ) : Continuous (mode a) :=
  continuous_iff_continuousAt.mpr fun s => (mode_deriv a s).continuousAt

theorem mode_memLp (a : ℂ) (ha : 0 < a.re) : MemLp (mode a) 2 half := by
  rw [memLp_two_iff_integrable_sq_norm (mode_continuous a).aestronglyMeasurable]
  have eq (s : ℝ) : ‖mode a s‖ ^ 2 = Real.exp ((-2*a.re)*s) := by
    rw [mode,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.neg_re,mul_zero,sub_zero,sq,← Real.exp_add]
    congr 1
    ring
  simp_rw [eq]
  exact integrableOn_exp_mul_Ioi (by linarith) 0

def modeH (a : ℂ) (ha : 0 < a.re) : H := (mode_memLp a ha).toLp (mode a)

theorem modeH_ae (a : ℂ) (ha : 0 < a.re) : ⇑(modeH a ha) =ᵐ[half] mode a :=
  (mode_memLp a ha).coeFn_toLp

/-- Before imposing boundary traces each mode admits an entire compatible jet. -/
def modeJet (a : ℂ) (ha : 0 < a.re) : Jet := fun i => (-a)^i.val • modeH a ha

theorem modeJet_ae (a : ℂ) (ha : 0 < a.re) (i : Fin 5) :
    ⇑(modeJet a ha i) =ᵐ[half] fun s => (-a)^i.val * mode a s := by
  filter_upwards [Lp.coeFn_smul ((-a)^i.val) (modeH a ha),modeH_ae a ha] with s hs hm
  rw [modeJet,hs,Pi.smul_apply,hm,smul_eq_mul]

theorem modeJet_rep (a : ℂ) (ha : 0 < a.re) (i : Fin 4) (s : ℝ) (hs : 0 ≤ s) :
    rep (modeJet a ha i.castSucc) (modeJet a ha i.succ) s = (-a)^i.val * mode a s := by
  apply rep_eq _ _ (modeJet_ae a ha i.castSucc).symm (modeJet_ae a ha i.succ).symm _ s hs
  intro x y _ _
  have hd (t : ℝ) : HasDerivAt (fun r => (-a)^i.val * mode a r)
      ((-a)^i.succ.val * mode a t) t := by
    apply ((mode_deriv a t).const_mul ((-a)^i.val)).congr_deriv
    rw [Fin.val_succ,pow_succ,mul_assoc]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    ((continuous_const.mul (mode_continuous a)).intervalIntegrable x y)).symm

theorem modeJet_compatible (a : ℂ) (ha : 0 < a.re) : Compatible (modeJet a ha) := by
  intro i
  filter_upwards [half_pos,modeJet_ae a ha i.castSucc] with s hs he
  exact (modeJet_rep a ha i s hs.le).trans he.symm

theorem modeJet_boundary (a : ℂ) (ha : 0 < a.re) (i : Fin 4) :
    boundary (modeJet a ha) i = (-a)^i.val := by
  rw [boundary,modeJet_rep _ _ _ _ le_rfl]
  simp [mode]

private theorem compatible_add {d e : Jet} (hd : Compatible d) (he : Compatible e) :
    Compatible (d+e) := by
  intro i
  filter_upwards [half_pos,hd i,he i,Lp.coeFn_add (d i.castSucc) (e i.castSucc)]
    with s hs h₁ h₂ h₃
  simp only [Pi.add_apply,rep_add _ _ _ _ s hs.le,h₁,h₂,h₃]

private theorem compatible_smul {d : Jet} (c : ℂ) (hd : Compatible d) :
    Compatible (c • d) := by
  intro i
  filter_upwards [half_pos,hd i,Lp.coeFn_smul c (d i.castSucc)] with s hs h₁ h₂
  simp only [Pi.smul_apply,rep_smul c _ _ s hs.le,h₁,h₂,smul_eq_mul]

private theorem boundary_add (d e : Jet) (i : Fin 4) :
    boundary (d+e) i = boundary d i + boundary e i := rep_add _ _ _ _ 0 le_rfl

private theorem boundary_smul (u : ℂ) (d : Jet) (i : Fin 4) :
    boundary (u • d) i = u * boundary d i := rep_smul u _ _ 0 le_rfl

/-- The same differential expression on all jets, with no boundary conditions. -/
private def symbolMap (z : ℂ) : Jet →ₗ[ℂ] H :=
  let p (i : Fin 5) : Jet →ₗ[ℂ] H := LinearMap.proj i
  z • p 0 - (-p 4 - (5/2:ℂ) • p 2 - (2:ℂ) • p 0 - ((0:ℝ):ℂ) • p 1)

private theorem symbol_mode (a : ℂ) (ha : 0 < a.re) (z : ℂ) :
    symbolMap z (modeJet a ha) = (a^4+5/2*a^2+2+z) • modeH a ha := by
  let m := modeH a ha
  change z • ((-a)^0 • m) - (-((-a)^4 • m) - (5/2:ℂ) • ((-a)^2 • m) -
    (2:ℂ) • ((-a)^0 • m) - ((0:ℝ):ℂ) • ((-a)^1 • m)) = _
  rw [Complex.ofReal_zero]
  simp only [smul_smul,← neg_smul,← sub_smul]
  apply congrArg (fun t : ℂ => t • m)
  ring

/-- Two trace cancellations suffice to realize the full three-mode expression
as the image of a vector of the half-line domain. -/
theorem three_modes {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re)
    {u v : ℂ} (h₀ : 1+u+v=0) (h₂ : a^2+u*b^2+v*c^2=0) (z : ℂ) :
    ∃ d : D, (pencil (farL 0) z) d =
      (a^4+5/2*a^2+2+z) • modeH a ha +
      (u*(b^4+5/2*b^2+2+z)) • modeH b hb +
      (v*(c^4+5/2*c^2+2+z)) • modeH c hc := by
  let d := modeJet a ha + u • modeJet b hb + v • modeJet c hc
  have hd : d ∈ domain := by
    refine ⟨compatible_add (compatible_add (modeJet_compatible a ha)
      (compatible_smul u (modeJet_compatible b hb)))
      (compatible_smul v (modeJet_compatible c hc)),?_,?_⟩
    · simp only [d,boundary_add,boundary_smul,modeJet_boundary]
      simpa using h₀
    · simp only [d,boundary_add,boundary_smul,modeJet_boundary]
      change (-a)^2 + u*(-b)^2 + v*(-c)^2 = 0
      simpa only [neg_sq] using h₂
  refine ⟨⟨d,hd⟩,?_⟩
  change symbolMap z d = _
  simp only [d,map_add,map_smul,symbol_mode,smul_smul]

end LengthGrowth.RotatingFront.Rows
#print axioms LengthGrowth.RotatingFront.Rows.modeH_ae
#print axioms LengthGrowth.RotatingFront.Rows.three_modes
