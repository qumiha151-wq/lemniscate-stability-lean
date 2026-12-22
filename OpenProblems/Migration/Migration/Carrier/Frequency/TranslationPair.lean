import Migration.Carrier.Frequency.CellPairing

/-! # The two real translation moments are precisely the complex orthogonality conditions -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency

variable {f g : ℝ → ℂ} {a b : ℝ → ℝ}

def Translation (g : ℝ → ℂ) :=
  ∃ U V W Z : ℝ, g = pairC (translate U V) (translate W Z)

def Centered (f : ℝ → ℂ) :=
  Balanced (fun x => (f x).re) ∧ Balanced (fun x => (f x).im)

theorem pairing_symm (f g : ℝ → ℂ) : conj (pairing f g) = pairing g f := by
  rw [pairing,avg_conj,pairing]
  apply congrArg avg
  funext x
  rw [map_mul,starRingEnd_self_apply,mul_comm (f x)]

theorem pairing_add (h : Continuous f) (c : Continuous g) {k : ℝ → ℂ} (d : Continuous k) :
    pairing f (fun x => g x + k x) = pairing f g + pairing f k := by
  simp only [pairing,mul_add]
  exact avg_add (h.star.mul c) (h.star.mul d)

theorem translated_zero (h : Continuous a) (p : Balanced a) (U V : ℝ) :
    avg (fun x => ((translate U V x:ℝ):ℂ) * (a x:ℂ)) = 0 := by
  have e : moment (translate U V) a = 0 := by
    rw [moment_comm,moment_translate h,moment_comm a ty,moment_comm a tx,p.1,p.2]
    ring
  unfold moment prim at e
  simp only [avg,← Complex.ofReal_mul,intervalIntegral.integral_ofReal,e,Complex.ofReal_zero,mul_zero]

theorem single_zero (h : Continuous f) (p : Centered f) (U V : ℝ) :
    avg (fun x => (translate U V x:ℂ)*f x) = 0 := by
  let t := translate U V
  let a := fun x => (f x).re
  let b := fun x => (f x).im
  have j := Complex.continuous_ofReal.comp (translate_cont U V)
  have d : (fun x => (translate U V x:ℂ)*f x) =
      fun x => (t x:ℂ)*(a x:ℂ) + Complex.I*((t x:ℂ)*(b x:ℂ)) := by
    funext x
    change (t x:ℂ) * f x = _
    rw [show f x = _ from (Complex.re_add_im (f x)).symm]
    unfold a b
    ring
  rw [d,avg_add,avg_const_mul]
  · unfold t
    rw [translated_zero (a := a) (Complex.continuous_re.comp h) p.1,
      translated_zero (a := b) (Complex.continuous_im.comp h) p.2,mul_zero,add_zero]
  · exact j.mul (Complex.continuous_ofReal.comp (Complex.continuous_re.comp h))
  · exact continuous_const.mul (j.mul (Complex.continuous_ofReal.comp (Complex.continuous_im.comp h)))

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.pairing_symm
#print axioms MigrationGeometry.Carrier.Frequency.translated_zero
#print axioms MigrationGeometry.Carrier.Frequency.single_zero
