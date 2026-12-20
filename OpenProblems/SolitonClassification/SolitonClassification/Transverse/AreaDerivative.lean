import SolitonClassification.Transverse.EllipseTensor

/-! # Cancellation of the real component in the transverse first integral -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem conjugate_d {f : ℝ → ℂ} {t : ℝ} {d : ℂ} (k : HasDerivAt f d t) :
    HasDerivAt (fun x => conj (f x)) (conj d) t :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t k

theorem imag_d {f : ℝ → ℂ} {t : ℝ} {d : ℂ} (k : HasDerivAt f d t) :
    HasDerivAt (fun x => (f x).im) d.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t k

namespace Trip

variable {L q c : ℝ} (p : Trip L q c)
variable {t : ℝ}

def cross (s : ℝ) := (conj (p.rootVector s) * p.flow.Y s).im
def crossRate (s : ℝ) :=
  conj (p.reaction s)*p.flow.Y s + conj (p.flow.W s)*p.impulse s

theorem stress_root (s : ℝ) : p.flow.W s = p.flow.r s*p.rootVector s := by
  rcases eq_or_ne (p.flow.r s) 0 with h|h
  · have a := p.flow.r_sq s
    rw [h] at a
    have k : ‖p.flow.W s‖ = 0 := show p.flow.w s = 0 by linarith
    rw [norm_eq_zero.mp k,h,Complex.ofReal_zero,zero_mul]
  · rw [rootVector,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h)]

theorem cross_d (i : t ∈ Icc 0 rightTime) :
    HasDerivAt p.cross ((p.crossRate t).im / p.flow.r t) t := by
  have u := p.root_ne i
  apply (imag_d ((conjugate_d (p.root_d i)).mul (p.flow.dY t))).congr_deriv
  have b : conj (p.rootRate t/(p.flow.r t:ℂ))*p.flow.Y t +
      conj (p.rootVector t)*p.flow.T t =
      (p.crossRate t-conj (p.flow.Y t)*p.flow.Y t/3 +
         (p.flow.w t:ℂ)*γ*conj (p.flow.e t)*p.flow.e t)/(p.flow.r t:ℂ) := by
    rw [crossRate,reaction,impulse,p.flow.w_factor (p.live i),rootVector,
      p.flow.w_factor (p.live i)]
    simp only [map_add,map_div₀,map_mul,map_ofNat,Complex.conj_ofReal]
    field_simp
    ring
  rw [b,show (3:ℂ) = ((3:ℝ):ℂ) by norm_num,Complex.div_ofReal_im,Complex.add_im,Complex.sub_im,Complex.div_ofReal_im]
  simp [Complex.mul_im]
  ring

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.cross_d
