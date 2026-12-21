import LengthGrowth.TwoEnds.WeakRows
import LengthGrowth.ActualFlow.PassWeak

/-! # Affine rescaling of a weak time derivative using only a spatial first derivative -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Weak
variable {f g p q : ℝ → ℝ → ℝ}



def flat (l w : ℝ) (f : ℝ → ℝ → ℝ) (t z : ℝ) :=
  f t (lengthAt l w t * z)

def velocity (l w : ℝ) (v q : ℝ → ℝ → ℝ) (t z : ℝ) :=
  flat l w q t z + w*z*flat l w v t z

private theorem transformed_pair (φ : Test 1 0) (hR : 1 ≤ R) (hw : 0 ≤ w)
    (ht : 0 ≤ t) (u v q : ℝ → ℝ) (z : ℝ) :
    let ψ := φ.rescale hR hw
    let L := lengthAt R w t
    (φ.dt t z).re*u (L*z) + (φ.f (t,z)).re*(q (L*z) + w*z*v (L*z)) =
      L*((ψ.dt t (L*z)).re*u (L*z) + (ψ.f (t,L*z)).re*q (L*z)) +
      φ.passTerm L w t u v z := by
  have hl : 1 ≤ lengthAt R w t :=
    hR.trans (le_add_of_nonneg_right (mul_nonneg hw (le_max_right _ _)))
  have hn := (zero_lt_one.trans_le hl).ne'
  dsimp only
  rw [φ.rescale_dt hR hw ht,φ.rescale_f hR hw ht]
  simp only [mul_div_cancel_left₀ _ hn,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.add_re,zero_mul,sub_zero,Test.passTerm]
  field_simp
  ring

theorem affine (h : unweighted R w f q) (hR : 1 ≤ R) (hw : 0 ≤ w)
    (c : ∀ t, 0 ≤ t → Continuous (p t))
    (d : ∀ t, 0 ≤ t → ∀ s, HasDerivAt (f t) (p t s) s) :
    unweighted 1 0 (flat R w f) (velocity R w p q) := by
  intro φ
  let ψ := φ.rescale hR hw
  let b := fun t x => (ψ.dt t x).re*f t x + (ψ.f (t,x)).re*q t x
  let G := fun t z => (φ.dt t z).re*flat R w f t z +
    (φ.f (t,z)).re*velocity R w p q t z
  obtain ⟨hi,hj,hk⟩ := h ψ
  have he : ∀ᵐ t ∂half, IntegrableOn (G t) (Ioc 0 1) ∧
      (∫ z in Ioc (0:ℝ) 1, G t z) = ∫ x in Ioc (0:ℝ) (lengthAt R w t), b t x := by
    filter_upwards [half_pos,hi] with t ht hf
    have hl : 1 ≤ lengthAt R w t :=
      hR.trans (le_add_of_nonneg_right (mul_nonneg hw (le_max_right _ _)))
    obtain ⟨hd,hc,hb⟩ := φ.pass_term (lengthAt R w t) w t (d t ht.le) (c t ht.le)
    exact pass_integral (zero_lt_one.trans_le hl) hf hd hc hb
      (transformed_pair φ hR hw ht.le _ _ _)
  have eq : (fun t => ∫ z in Ioc (0:ℝ) 1, G t z) =ᵐ[half]
      fun t => ∫ x in Ioc (0:ℝ) (lengthAt R w t), b t x :=
    he.mono (fun _ h => h.2)
  have h1 (t : ℝ) : lengthAt 1 0 t = 1 := by simp [lengthAt]
  simp only [h1]
  exact ⟨he.mono (fun _ h => h.1),hj.congr eq.symm,(integral_congr_ae eq).trans hk⟩


end Weak
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Weak.affine
