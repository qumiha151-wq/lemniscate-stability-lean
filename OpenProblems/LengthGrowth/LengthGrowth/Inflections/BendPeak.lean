import LengthGrowth.Inflections.EnergyProduct

/-! # A strict overshoot forces the curvature maximum into a compact core -/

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


theorem overshoot (ha : Matching.Front a) :
    ∃ s ∈ Icc (0:ℝ) 1, 7/5 < |a.k s| := by
  by_contra! h
  have hi (x : ℝ) (i : x ∈ Icc (0:ℝ) 1) : a.p x ≤ a.p 0 + 39/20*x := by
    have g := primitive_compare (f:=a.p) (g:=fun s => 39/20*s) (G:=fun _ => 39/20)
      i.1 a.dp (fun t => by simpa only [mul_one] using (hasDerivAt_id' t).const_mul (39/20)) (by
        intro t ht
        apply (abs_sub _ _).trans
        rw [abs_div,abs_pow,abs_of_pos (by norm_num : 0 < (2:ℝ))]
        have u := pow_le_pow_left₀ (abs_nonneg _) (h t ⟨ht.1,ht.2.trans i.2⟩) 3
        linarith [force_le ha ht.1,ht.2,i.2])
    linarith [(abs_le.mp g).2]
  have d (s : ℝ) :
      HasDerivAt (fun x => a.p 0*x+39/40*x^2-a.k x) (a.p 0+39/20*s-a.p s) s := by
    apply (((hasDerivAt_id' s).const_mul (a.p 0)).add
      (((hasDerivAt_id' s).pow 2).const_mul (39/40))).sub (a.dk s) |>.congr_deriv
    ring
  have v := increasing zero_le_one (fun s _ => d s) (fun s i => sub_nonneg.mpr (hi s i))
  rw [ha.origin.1] at v
  linarith [ha.slope.2,(abs_le.mp (h 1 (right_mem_Icc.mpr zero_le_one))).1]

theorem global_peak (e : Evolution a C R B η l W Q) :
    ∃ s ∈ Icc (0:ℝ) 112, 7/5 < |a.k s| ∧ ∀ x, |a.k x| ≤ |a.k s| := by
  obtain ⟨s,i,d⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0:ℝ) ≤ 112 by norm_num)) (cont_k a).abs.continuousOn
  obtain ⟨z,j,v⟩ := overshoot e.initial
  have p : 7/5 < |a.k s| := v.trans_le (d (show z ∈ Icc (0:ℝ) 112 from ⟨j.1,by linarith [j.2]⟩))
  have g (x) (hx : 0 ≤ x) : |a.k x| ≤ |a.k s| := by
    rcases le_total x 112 with u|u
    · exact d ⟨hx,u⟩
    have r : ‖a.k x-1‖ ≤ 2/10^10 * Real.exp (-(x-112)/8) :=
      (norm_le_pi_norm _ (0:Fin 4)).trans (e.initial.decay x u)
    have b : Real.exp (-(x-112)/8) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [Real.norm_eq_abs,abs_le] at r
    rw [abs_le]
    constructor <;> linarith
  refine ⟨s,i,p,fun x => ?_⟩
  rcases le_total 0 x with m|m
  · exact g x m
  simpa only [(e.initial.parity x).1,abs_neg] using g (-x) (neg_nonneg.mpr m)

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.overshoot
#print axioms LengthGrowth.Inflections.global_peak
