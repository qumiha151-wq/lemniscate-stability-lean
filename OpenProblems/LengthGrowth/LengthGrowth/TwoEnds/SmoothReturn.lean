import LengthGrowth.TwoEnds.InitialMatching

/-! # Smooth periodic reflection of an arc constant near both joins -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows LengthGrowth.RotatingFront.Rows.Join

open Real

variable {a : Profile} {M L R : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

open LengthGrowth.Inflections

theorem smooth_folded (c : ContDiff ℝ ∞ f) {b d : ℝ}
    (p : f =ᶠ[𝓝 0] fun _ => b) (q : f =ᶠ[𝓝 2] fun _ => d) :
    ContDiff ℝ ∞ (folded f) := by
  have z : ContDiffAt ℝ ∞ (folded f) 0 := by
    apply (contDiffAt_const (c:=b)).congr_of_eventuallyEq
    have v : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
      have u : Continuous (fun x : ℝ => -x) := by fun_prop
      simpa using u.continuousAt (x:=0) |>.tendsto
    filter_upwards [p,v.eventually p,Ioo_mem_nhds (by norm_num : (-2:ℝ) < 0)
      (by norm_num : (0:ℝ) < 2)] with x i j k
    rcases le_or_gt 0 x with r|r
    · exact (folded_left ⟨r,k.2.le⟩).trans i
    rw [← folded_period f x,folded_right (by constructor <;> linarith [k.1] : x+4 ∈ Ico (2:ℝ) 4),
      show 4-(x+4) = -x by ring]
    exact j
  have w : ContDiffAt ℝ ∞ (folded f) 2 := by
    apply (contDiffAt_const (c:=d)).congr_of_eventuallyEq
    have v : Tendsto (fun x : ℝ => 4-x) (𝓝 2) (𝓝 2) := by
      have u : Continuous (fun x : ℝ => 4-x) := by fun_prop
      convert u.continuousAt (x:=2) |>.tendsto using 2
      norm_num
    filter_upwards [q,v.eventually q,Ioo_mem_nhds (by norm_num : (0:ℝ) < 2)
      (by norm_num : (2:ℝ) < 4)] with x i j k
    rcases le_total x 2 with r|r
    · exact (folded_left ⟨k.1.le,r⟩).trans i
    exact (folded_right ⟨r,k.2⟩).trans j
  have h (x) (i : x ∈ Ico (0:ℝ) 4) : ContDiffAt ℝ ∞ (folded f) x := by
    rcases i.1.eq_or_lt with r|r
    · rwa [← r]
    rcases lt_trichotomy x 2 with j|j|j
    · apply c.contDiffAt.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds r j] with y m
      exact folded_left ⟨m.1.le,m.2.le⟩
    · rwa [j]
    have a : ContDiff ℝ ∞ (fun y => f (4-y)) := c.comp (contDiff_const.sub contDiff_id)
    apply a.contDiffAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds j i.2] with y m
    exact folded_right ⟨m.1.le,m.2⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  have i : (0:ℝ) < 4 := by norm_num
  let n := toIcoDiv i 0 x
  have e : x-n • (4:ℝ) ∈ Ico (0:ℝ) 4 := by
    simpa only [toIcoMod,n,zero_add] using toIcoMod_mem_Ico i 0 x
  have a : ContDiffAt ℝ ∞ (fun y => y - n • (4:ℝ)) x := by fun_prop
  exact ((h _ e).comp x a).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => ((folded_period f).sub_zsmul_eq n).symm)

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.smooth_folded
