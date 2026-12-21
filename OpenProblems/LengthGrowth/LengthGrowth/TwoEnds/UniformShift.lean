import LengthGrowth.TwoEnds.LoadShift

/-! # One perturbation threshold for all larger lengths and no loss of time weight -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Cut
variable {M : ArmModel a}

variable {P Q : ℝ → ℝ → Loads → PairFields → Prop}

def SmallShift (P Q : ℝ → ℝ → Loads → PairFields → Prop) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R → ∀ l m, R ≤ l → R ≤ m →
    ∃ T : PairFields →L[ℝ] Loads, ‖T‖ ≤ K * damp R ∧ Shifts (P l m) (Q l m) T

theorem UniformInverse.shift (h : UniformInverse w η P) (j : SmallShift P Q) :
    UniformInverse w η Q := by
  obtain ⟨N,C,n,c,r⟩ := h
  obtain ⟨K,k,q⟩ := j
  have z : Tendsto (fun R => K * damp R * C) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (damp_zero.const_mul K).mul_const C
  obtain ⟨R,b,e⟩ := ((eventually_ge_atTop N).and
    (z.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))).exists
  refine ⟨R,C*2,n.trans b,mul_nonneg c (by norm_num),fun l m hl hm => ?_⟩
  obtain ⟨U⟩ := r l m (b.trans hl) (b.trans hm)
  obtain ⟨T,u,y⟩ := q R (by linarith) l m hl hm
  exact U.shift c T y ((mul_le_mul_of_nonneg_right u c).trans e.le)

theorem change_shift (M : ArmModel a) (h : Matching.Front a) :
    SmallShift (ReferenceLaw M) (TruncatedLaw a) := by
  have hw : 0 ≤ a.w := by linarith [h.freq.1]
  obtain ⟨C,c,g⟩ := (change_small h).onTime
  refine ⟨C,c,fun R hR l m p q => ?_⟩
  obtain ⟨T,b,u⟩ := g R hR _ (length_cont l a.w) (fun t => p.trans (length_min hw l t))
  obtain ⟨U,d,v⟩ := g R hR _ (length_cont m a.w) (fun t => q.trans (length_min hw m t))
  exact ⟨T.prodMap U,two_load_bound (mul_nonneg c (damp_pos _).le) b d,
    fun _ _ k => shift_pair u v k⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.UniformInverse.shift
#print axioms LengthGrowth.TwoEnds.change_shift
