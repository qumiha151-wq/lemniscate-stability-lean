import SolitonClassification.Excess.InteriorAngle

/-! # Chord direction and the squared tangent integral in physical units -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section
variable {p : Profile} {P : ℕ → Profile} {C s t x y : ℝ} {E : ℂ}

namespace ReturnArc

def gap (p : Profile) (s t : ℝ) := t-s-‖p.X t-p.X s‖
def unitChord (p : Profile) (s t : ℝ) := (p.X t-p.X s)/(‖p.X t-p.X s‖:ℂ)

theorem gap_nonneg (p : Profile) (u : s≤t) : 0≤gap p s t := sub_nonneg.mpr (point_lip p u)

theorem gap_le (p : Profile) (h : ‖E‖=1) (s t : ℝ) : gap p s t≤waste p E s t := by
  apply sub_le_sub_left
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,RCLike.norm_conj,h,mul_one]

theorem unit_norm (l : 0<‖p.X t-p.X s‖) : ‖unitChord p s t‖=1 := by
  rw [unitChord,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos l,div_self l.ne']

theorem deficit (l : 0<‖p.X t-p.X s‖) :
    waste p (unitChord p s t) s t=gap p s t := by
  rw [waste,unitChord,map_div₀,Complex.conj_ofReal,←mul_div_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,←Complex.ofReal_div,sq,mul_div_cancel_right₀ _ l.ne',Complex.ofReal_re]
  rfl

theorem stability (l : 1≤‖p.X t-p.X s‖) (i : s≤t) (h : ‖E‖=1) :
    ‖unitChord p s t-E‖^2≤2*waste p E s t := by
  have m := zero_lt_one.trans_le l
  have u := project_sq (unitChord p s t) h 1
  rw [unit_norm m,Complex.ofReal_one,one_mul,one_pow,mul_one] at u
  have a : ‖p.X t-p.X s‖*(unitChord p s t*conj E).re=((p.X t-p.X s)*conj E).re := by
    rw [←Complex.re_ofReal_mul,←mul_assoc,unitChord,mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr m.ne')]
  unfold waste
  linarith only [congrArg (fun x => ‖p.X t-p.X s‖*x) u,a,point_lip p i,
    le_mul_of_one_le_left (sq_nonneg (‖unitChord p s t-E‖)) l]

end ReturnArc

end

/-! ## Convergence of the actual chord direction and the chord-based tangent identity -/

section
variable {p : Profile} {P : ℕ → Profile} {C s t x y : ℝ} {E : ℂ}

open ReturnArc Winding

def chordUnit (p : Profile) (C : ℝ) := unitChord p (afterWave p C) (beforeWave p C)

namespace Vanishing
variable (g : Vanishing P) (h : ∀ᶠ n in atTop, Narrow (P n) C)
include g h

theorem long_chord :
    ∀ᶠ n in atTop, afterWave (P n) C ≤ beforeWave (P n) C ∧
      1≤‖(P n).X (beforeWave (P n) C)-(P n).X (afterWave (P n) C)‖ := by
  filter_upwards [clearance g h,ordered g,g.high.eventually_ge_atTop (1/margin),
    (g.physical_loss h).eventually_lt_const zero_lt_one] with n u k l j
  have b := (div_le_iff₀ margin_pos).mp l
  have a := gap_le (P n) (inward_norm (P n)) (afterWave (P n) C) (beforeWave (P n) C)
  rw [period_waste] at a
  unfold gap at a
  constructor <;> linarith only [u.1,u.2,k,b,a,j]

theorem chord_direction :
    Tendsto (fun n => chordUnit (P n) C-inward (P n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have k := ((g.physical_loss h).const_mul 2).sqrt
  rw [mul_zero,Real.sqrt_zero] at k
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ k
  filter_upwards [g.long_chord h] with n i
  have b := Real.sqrt_le_sqrt (stability i.2 i.1 (inward_norm (P n)))
  rwa [period_waste,Real.sqrt_sq (norm_nonneg _)] at b

theorem chord_integral :
    Tendsto (fun n => ∫ x in afterWave (P n) C..beforeWave (P n) C,
      ‖(P n).T x-chordUnit (P n) C‖^2) atTop (𝓝 0) := by
  have k := (g.physical_loss h).const_mul 2
  rw [mul_zero] at k
  refine squeeze_zero' ?_ ?_ k
  · filter_upwards [g.long_chord h] with n i
    have l := zero_lt_one.trans_le i.2
    rw [chordUnit,waste_integral _ (unit_norm l),deficit l]
    exact mul_nonneg (by norm_num) (gap_nonneg _ i.1)
  filter_upwards [g.long_chord h] with n i
  have l := zero_lt_one.trans_le i.2
  rw [chordUnit,waste_integral _ (unit_norm l),deficit l,←period_waste]
  exact mul_le_mul_of_nonneg_left (gap_le _ (inward_norm (P n)) _ _) (by norm_num)

end Vanishing

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.ReturnArc.deficit
#print axioms ClosedSimilarity.Limits.Excess.ReturnArc.stability
#print axioms ClosedSimilarity.Limits.Excess.Vanishing.long_chord
#print axioms ClosedSimilarity.Limits.Excess.Vanishing.chord_direction
#print axioms ClosedSimilarity.Limits.Excess.Vanishing.chord_integral
