import LengthGrowth.ActualFlow.PassIntegral
import LengthGrowth.ActualFlow.PassTest
import LengthGrowth.ActualFlow.ReadWeak

/-! Weak time derivatives under x = L(t) z. Work at the level of the
test identity, so no pointwise differentiability in time is needed. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching


variable {R ω t : ℝ} {u v q : ℝ → ℝ}
variable {J : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}

def fixedValue (R ω : ℝ) (J : ℝ → Fin 5 → ℝ → ℝ) (t z : ℝ) :=
  J t 0 (lengthAt R ω t*z)

def fixedDot (R ω : ℝ) (J : ℝ → Fin 5 → ℝ → ℝ) (Q : ℝ → ℝ → ℝ) (t z : ℝ) :=
  Q t (lengthAt R ω t*z) + ω*z*J t 1 (lengthAt R ω t*z)

private theorem transformed_pair (φ : Test 1 0) (hR : 1 ≤ R) (hw : 0 ≤ ω)
    (ht : 0 ≤ t) (u v q : ℝ → ℝ) (z : ℝ) :
    let ψ := φ.rescale hR hw
    let L := lengthAt R ω t
    (φ.dt t z).re*u (L*z) + (φ.f (t,z)).re*(q (L*z) + ω*z*v (L*z)) =
      L*((ψ.dt t (L*z)).re*u (L*z) + (ψ.f (t,L*z)).re*q (L*z)) +
      φ.passTerm L ω t u v z := by
  have hl : 1 ≤ lengthAt R ω t :=
    hR.trans (le_add_of_nonneg_right (mul_nonneg hw (le_max_right _ _)))
  have hn := (zero_lt_one.trans_le hl).ne'
  dsimp only
  rw [φ.rescale_dt hR hw ht,φ.rescale_f hR hw ht]
  simp only [mul_div_cancel_left₀ _ hn,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.add_re,zero_mul,sub_zero,Test.passTerm]
  field_simp
  ring

theorem ReadSolution.fixed_weak (h : ReadSolution R ω J Q) (hR : 1 ≤ R) (hw : 0 ≤ ω) :
    unweighted 1 0 (fixedValue R ω J) (fixedDot R ω J Q) := by
  intro φ
  let ψ := φ.rescale hR hw
  let f := fun t x => (ψ.dt t x).re*J t 0 x + (ψ.f (t,x)).re*Q t x
  let g := fun t z => (φ.dt t z).re*fixedValue R ω J t z +
    (φ.f (t,z)).re*fixedDot R ω J Q t z
  obtain ⟨hi,hj,hk⟩ := h.weak ψ
  have he : ∀ᵐ t ∂half, IntegrableOn (g t) (Ioc 0 1) ∧
      (∫ z in Ioc (0:ℝ) 1, g t z) = ∫ x in Ioc (0:ℝ) (lengthAt R ω t), f t x := by
    filter_upwards [half_pos,hi,h.space] with t ht hf hs
    have hl : 1 ≤ lengthAt R ω t :=
      hR.trans (le_add_of_nonneg_right (mul_nonneg hw (le_max_right _ _)))
    obtain ⟨hd,hc,hb⟩ := φ.pass_term (lengthAt R ω t) ω t hs.d₀ hs.c₁
    exact pass_integral (zero_lt_one.trans_le hl) hf hd hc hb
      (transformed_pair φ hR hw ht.le _ _ _)
  have eq : (fun t => ∫ z in Ioc (0:ℝ) 1, g t z) =ᵐ[half]
      fun t => ∫ x in Ioc (0:ℝ) (lengthAt R ω t), f t x :=
    he.mono (fun _ h => h.2)
  have h1 (t : ℝ) : lengthAt 1 0 t = 1 := by simp [lengthAt]
  simp only [h1]
  exact ⟨he.mono (fun _ h => h.1),hj.congr eq.symm,(integral_congr_ae eq).trans hk⟩

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadSolution.fixed_weak
