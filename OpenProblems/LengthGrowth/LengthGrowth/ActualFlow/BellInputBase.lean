import LengthGrowth.ActualFlow.BellTail
import LengthGrowth.ActualFlow.ReadBell
import LengthGrowth.ActualFlow.ReadJet

/-! The physical perturbation in the reference coordinate, and the
time envelope for all its truncated profile rows. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

theorem tailRow_cont (a : Profile) (L b : ℝ) (i : ℕ) :
    Continuous (tailRow a L b i) := by
  have hd := contDiff_infty.mp ((truncated_smooth a (L+b)).sub a.smooth.1) i
  exact (hd.continuous_iteratedDeriv i le_rfl).comp (continuous_const.mul continuous_id)

private theorem pen_square :
    ∀ᶠ L : ℝ in atTop, L^2 * Real.exp (-(1/128)*L) ≤ 1 := by
  have ht : Tendsto (fun L : ℝ => L / 128) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hm := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht).const_mul (128^2)
  rw [mul_zero] at hm
  filter_upwards [hm.eventually (gt_mem_nhds zero_lt_one)] with L hL
  exact le_trans (le_of_eq (by
    simp only [Function.comp_apply,show -(1/128)*L = -(L/128) by ring]
    ring)) (le_of_lt hL)

theorem pen_envelope {ω η : ℝ} (hw : 0 < ω) (hη : η ≤ ω/256) :
    ∀ᶠ R : ℝ in atTop, ∀ t : ℝ, 0 ≤ t →
      Real.exp (-(1/64)*lengthAt R ω t) * Real.sqrt (lengthAt R ω t) ≤
        1/R * Real.exp (-η*t) := by
  obtain ⟨L₀,hlim⟩ := eventually_atTop.1 pen_square
  filter_upwards [eventually_ge_atTop L₀,eventually_ge_atTop (1:ℝ)] with R hR h₁ t ht
  let L := lengthAt R ω t
  have hr := zero_lt_one.trans_le h₁
  have hl : R ≤ L := length_min hw.le R t
  have hp := hr.trans_le hl
  have hs : Real.sqrt L ≤ L := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hp.le).mp
    rw [Real.sq_sqrt hp.le]
    exact le_self_pow₀ (h₁.trans hl) (by decide)
  have he : Real.exp (-(1/128)*L) ≤ Real.exp (-η*t) := by
    apply Real.exp_le_exp.mpr
    unfold L lengthAt
    rw [max_eq_left ht]
    linarith [mul_le_mul_of_nonneg_right hη ht,mul_nonneg hw.le ht]
  rw [div_mul_eq_mul_div,one_mul]
  apply (le_div_iff₀ hr).mpr
  calc
    _ ≤ Real.exp (-(1/64)*L) * L * L := mul_le_mul
      (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le) hl hr.le (by positivity)
    _ = (L^2 * Real.exp (-(1/128)*L)) * Real.exp (-(1/128)*L) := by
      rw [mul_assoc (L^2), ← Real.exp_add, show -(1/128)*L + -(1/128)*L = -(1/64)*L by ring]
      ring
    _ ≤ _ := (mul_le_of_le_one_left (Real.exp_pos _).le (hlim L (hR.trans hl))).trans he

namespace ReadFamily
variable {a : Profile} {R D η K M N J ρ F T : ℝ}
    (S : ReadFamily a R D η K M N J ρ F T)

def pen (g : Forcing) (t : ℝ) (i : Fin 5) (x : ℝ) : ℝ :=
  let L := lengthAt R a.w t
  tailRow a L (S.offset g t) i.val x +
    (stretch L (S.offset g t))⁻¹ ^ i.val * S.init.P.pathJet g t i x

theorem pen_offset {g j : Forcing} (hg : readBall a R D η K M N J ρ g)
    (hj : readBall a R D η K M N J ρ j) (t : ℝ) :
    |S.offset g t - S.offset j t| ≤
      (1 + |sensitivity D a.w η K M N J|) * (R * ‖g-j‖) := by
  have hr := S.domain.long
  have hs : Real.sqrt R ≤ R := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (zero_le_one.trans hr)).mp
    rw [Real.sq_sqrt (zero_le_one.trans hr)]
    exact le_self_pow₀ hr (by decide)
  exact ((S.lip hg hj).2 t).trans (mul_le_mul
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
    (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) (by positivity) (by positivity))

end ReadFamily
end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.tailRow_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.pen_envelope
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.pen_offset
