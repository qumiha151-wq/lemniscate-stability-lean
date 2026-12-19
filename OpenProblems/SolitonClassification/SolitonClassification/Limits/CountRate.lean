import SolitonClassification.Limits.HighCount
import SolitonClassification.Limits.ThirdOscillation

/-! # Uniform root discrepancy on arbitrary finite arcs -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace StressWindow
variable {z : Motion} {C α : ℝ} (a : StressWindow z C α)
include a

theorem low_count {Z : Set ℝ} (o : ThirdControl z C) (r : RootChoice z Z) (s t : ℝ)
    (l : s≤t) (j : t-s≤spacing C*α^2)
    (w : ∀ x∈Icc s t, z.w x≤2*(C*α^2)) :
    countError Z α (fun x => cumulative z.r x/cycle) s t
      (2*C*α/cycle*(t-s)+3*α^3) := by
  obtain ⟨f,n⟩ := a.low_roots o s t j w
  have i : Ico s t ∩ Z ⊆ Icc s t ∩ {x|z.K x=0} :=
    fun x h => ⟨Ico_subset_Icc_self h.1,r.zero x h.2⟩
  have b : ((Ico s t ∩ Z).ncard:ℝ)≤3 := by
    exact_mod_cast (ncard_le_ncard i f).trans n
  have u := a.pos
  have c := a.Cpos
  have p := cycle_pos
  have k : increment (fun x => cumulative z.r x/cycle) s t (2*C*α/cycle*(t-s)) := by
    apply derivative_increment l
    intro x m
    refine ⟨_,(cumulative_d z.r_c x).div_const cycle,?_⟩
    rw [abs_div,abs_of_pos p,abs_of_nonneg (z.r_nn x)]
    exact div_le_div_of_nonneg_right (a.low (w x m)) p.le
  refine ⟨f.subset i,(abs_sub _ _).trans ?_⟩
  rw [add_comm _ (3*α^3),abs_of_nonneg (by positivity : 0≤α^3*((Ico s t ∩ Z).ncard:ℝ))]
  exact add_le_add ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq (mul_comm ..)) k

theorem count_error {Z : Set ℝ} (o : ThirdControl z C) (r : RootChoice z Z)
    (s t : ℝ) (l : s≤t) :
    (Ico s t ∩ Z).Finite ∧
    |α^3*(Ico s t ∩ Z).ncard-(∫ x in s..t, z.r x)/cycle|≤
      (2*C/cycle+9/spacing C+12)*(α^3+α*(t-s)) := by
  have u := a.pos
  have c := a.Cpos
  have p := cycle_pos
  have v := spacing_pos a.large
  have y := sub_nonneg.mpr l
  have g := count_estimate Z α (fun x => cumulative z.r x/cycle)
  have h := g.join (A:=2*C*α/cycle) (B:=3*α^3) (R:=9/spacing C*α)
    (δ:=spacing C*α^2) (J:=fun _ => 3*α^3) (η:=C*α^2)
    z.w_c (by positivity) (by positivity) (by positivity) (fun _ => by positivity)
    (by apply le_of_eq;field_simp;norm_num)
    (fun x y i j => a.enter x y i
      (j.trans (mul_le_of_le_one_left (sq_nonneg _) (spacing_le a.large))))
    (fun _ _ => le_rfl) (fun x y i j => g.mono i.le (a.high_count r x y i j)
      (by
        have m : α/cycle≤2*C*α/cycle :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_left u.le (by linarith [a.large])) p.le
        linarith [mul_le_mul_of_nonneg_right m (sub_nonneg.mpr i.le),
          show 0≤α^3 by positivity]))
    (a.low_count o r) s t l
  obtain ⟨e,k⟩ := h
  rw [←sub_div,cumulative_sub z.r_c,mul_div_right_comm (2*C) α cycle] at k
  exact ⟨e,k.trans (by
    linarith [show 0≤(2*C/cycle+9/spacing C)*α^3 by positivity,
      show 0≤α*(t-s) by positivity])⟩

end StressWindow

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.StressWindow.count_error
