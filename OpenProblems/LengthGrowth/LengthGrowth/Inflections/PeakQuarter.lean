import LengthGrowth.Inflections.BendPeak

/-! # The material maximum is attained on a representative quarter -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open LengthGrowth.Winding

variable {a : Profile} {C R B η : ℝ} {l : ℝ → ℝ}
variable {W : LoopData} {Q : ℝ → ℝ → ℝ}

variable {Z : ℝ → ℝ → ℝ}
variable (e : Evolution a C R B η l W Q) (h : Labels Z)
variable {b : ℝ}


def peak (k : ℝ → ℝ) := sSup (range (fun x => |k x|))

theorem profile_peak (v : Evolution a C R B η l W Q) :
    7/5 < peak a.k ∧ ∃ s ∈ Icc (0:ℝ) 112, |a.k s| = peak a.k ∧ ∀ x, |a.k x| ≤ |a.k s| := by
  obtain ⟨s,i,p,g⟩ := global_peak v
  have j : IsGreatest (range (fun x => |a.k x|)) |a.k s| := by
    refine ⟨⟨s,rfl⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    exact g x
  unfold peak
  rw [j.csSup_eq]
  exact ⟨p,s,i,rfl,g⟩

include e h

theorem peak_repr {t : ℝ} (ht : 0 ≤ t) :
    ∃ z ∈ Icc (0:ℝ) 1, loopScale t * peak (relabel (physK W) Z t) =
      |W (loopClock t) 0 z| ∧ ∀ y ∈ Icc (0:ℝ) 1, |W (loopClock t) 0 y| ≤ |W (loopClock t) 0 z| := by
  let f := W (loopClock t) 0
  have c : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (e.flow.mode_slope (loopClock_pos ht).le x).continuousAt
  obtain ⟨z,i,j⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) c.abs.continuousOn
  refine ⟨z,i,?_,fun y iy => j iy⟩
  have p := loopScale_pos t
  have v (x) : |relabel (physK W) Z t x| = (loopScale t)⁻¹ * |arcReflect f (Z t x)| := by
    change |(loopScale t)⁻¹ * arcReflect f (Z t x)| = _
    rw [abs_mul,abs_of_pos (inv_pos.mpr p)]
  have g : IsGreatest (range (fun x => |relabel (physK W) Z t x|)) ((loopScale t)⁻¹ * |f z|) := by
    constructor
    · obtain ⟨x,hx⟩ := (labels_change h ht).reaches ((arcReflect_periodic f).comp Complex.ofReal) z
      have r : arcReflect f (Z t x) = arcReflect f z := Complex.ofReal_inj.mp hx
      exact ⟨x,(v x).trans (by rw [r,arcReflect_eq f i])⟩
    rintro _ ⟨x,rfl⟩
    simp only [v]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr p).le
    obtain ⟨y,s,d,r⟩ := loop_cell (Z t x)
    have b : |s| = 1 := by rcases r.sign with hh|hh <;> simp [hh]
    change |arcMirror 0 f (Z t x)| ≤ |f z|
    rw [r.mirror,abs_mul,b,pow_zero,one_mul,one_mul]
    exact j r.mem
  unfold peak
  rw [g.csSup_eq,mul_inv_cancel_left₀ p.ne']

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.profile_peak
#print axioms LengthGrowth.Inflections.peak_repr
