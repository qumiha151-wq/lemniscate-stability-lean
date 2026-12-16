import CentroidEscape.ShortTransport

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

namespace Chord
open Metric
variable {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {F : (ι → ℝ) → Y} {p x y : ι → ℝ} {d M L r : ℝ}

/-- A quadratic midpoint bound and a single positive sample on each axis
    force a Lipschitz bound on the smaller box. No derivatives are used. -/
theorem box (c : Control F p d M) (hL : 0 ≤ L)
    (samples : ∀ i : ι, ‖F (p+d • Pi.single i 1)-F p‖ ≤ L*d)
    (small : 2*r ≤ d) (hx : x ∈ closedBall p r) (hy : y ∈ closedBall p r) :
    ‖F y-F x‖ ≤ Fintype.card ι * (L+20*M*d)*‖y-x‖ := by
  rw [mem_closedBall,dist_eq_norm] at hx hy
  let mix := fun (s : Finset ι) (i : ι) => if i ∈ s then y i else x i
  have hr := le_trans (norm_nonneg _) hx
  have coord (s : Finset ι) : ‖mix s - p‖ ≤ r := by
    rw [pi_norm_le_iff_of_nonneg hr]
    intro i
    rw [Pi.sub_apply]
    dsimp only [mix]
    split
    · exact (norm_le_pi_norm (y-p) i).trans hy
    · exact (norm_le_pi_norm (x-p) i).trans hx
  have sd : r ≤ d := by linarith
  have tn := norm_sub_le_norm_sub_add_norm_sub y p x
  rw [norm_sub_rev p x] at tn
  have dn : ‖y-x‖ ≤ d := by linarith only [tn,small,hx,hy]
  let K := L+20*M*d
  have hK : 0 ≤ K := add_nonneg hL (mul_nonneg (mul_nonneg (by norm_num) c.nonneg) c.positive.le)
  have axis (s : Finset ι) (i : ι) (hi : i ∉ s) :
      ‖F (mix (insert i s))-F (mix s)‖ ≤ K*‖y-x‖ := by
    have e : mix (insert i s) = mix s+(y i-x i) • Pi.single i (1:ℝ) := by
      ext j
      by_cases h : j=i
      · subst j; simp [mix,hi]
      · simp [mix,h]
    have u : ‖(Pi.single i 1 : ι → ℝ)‖=1 := by simp [Pi.norm_single]
    have v : |y i-x i|≤‖y-x‖ := by simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (y-x) i
    rcases le_total (x i) (y i) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at v
      rw [e]
      exact (propagate c u ((coord s).trans sd) (samples i)
        ⟨sub_nonneg.mpr h,v.trans dn⟩).trans (mul_le_mul_of_nonneg_left v hK)
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at v
      have eq : mix (insert i s)+(x i-y i) • Pi.single i (1:ℝ) = mix s := by rw [e]; module
      have a := propagate c u ((coord (insert i s)).trans sd) (samples i)
        (s:=x i-y i) ⟨sub_nonneg.mpr h,v.trans dn⟩
      rw [eq,norm_sub_rev] at a
      exact a.trans (mul_le_mul_of_nonneg_left v hK)
  have many (s : Finset ι) : ‖F (mix s)-F x‖ ≤ (s.card:ℝ)*K*‖y-x‖ := by
    induction s using Finset.induction_on with
    | empty =>
      have e : mix ∅ = x := by funext i; simp [mix]
      simp [e]
    | @insert i s h ih =>
      refine (norm_sub_le_norm_sub_add_norm_sub _ (F (mix s)) _).trans ?_
      rw [Finset.card_insert_of_notMem h,Nat.cast_add,Nat.cast_one]
      linarith only [axis s i h,ih]
  have f : mix Finset.univ = y := by funext i; simp [mix]
  simpa only [f,Finset.card_univ] using many Finset.univ
end Chord

end CentroidEscape.Short
#print axioms CentroidEscape.Short.Chord.box
