import SolitonClassification.ArcEndpoint
import SolitonClassification.BernAdjFlux
import SolitonClassification.TailComparison

noncomputable section
open Set Real Filter
open scoped Topology
namespace ClosedSimilarity.BernAdj

private theorem flux_left (A : ArcData) : ContinuousAt (flux A) A.l := by
  have cx := (A.dx A.l).continuousAt
  have id : flux A = fun t =>
      9/4 * h (A.x t) * (sin (A.x t) / A.k t) * A.y t +
      B (A.x t) * A.z t + C (A.x t) * A.d t := by
    funext t
    unfold flux
    ring
  rw [id]
  exact ((((continuousAt_const.mul (h_continuous.continuousAt.comp cx)).mul
    A.quotient_left).mul (A.dy A.l).continuousAt).add
      ((B_continuous.continuousAt.comp cx).mul (A.dz A.l).continuousAt)).add
      ((C_continuous.continuousAt.comp cx).mul (A.dd A.l).continuousAt)

/-- The adjoint boundary expression starts at zero and ends nonnegative.
It decreases strictly wherever the cubic defect is positive. -/
theorem arc_zero (A : ArcData) : A.y A.l = 0 := by
  obtain ⟨b,hb,endx⟩ := A.test_end
  have left : flux A A.l = 0 := by simp [flux,A.kl,A.zl,A.dl]
  have endcos : cos (A.x b) = -(2:ℝ)/3 := by
    rw [endx,cos_arccos (by norm_num) (by norm_num)]
  have right : 0 ≤ flux A b := by
    rw [flux,h_zero _ endcos,B_zero _ endcos]
    simp only [mul_zero,zero_mul,zero_div,zero_add]
    exact mul_nonneg (C_nonneg _ endcos (sin_pos_of_pos_of_lt_pi (A.xi b hb).1
      (A.xi b hb).2).le) (A.dn b (Ioo_subset_Icc_self hb))
  have sub : Ioo A.l b ⊆ Ioo A.l A.r := fun _ ht => ⟨ht.1,ht.2.trans hb.2⟩
  have ct : ContinuousOn (flux A) (Icc A.l b) := by
    intro t ht
    rcases ht.1.eq_or_lt with eq|lt
    · subst t
      exact (flux_left A).continuousWithinAt
    · exact (flux_deriv A t (A.kp t ⟨lt,ht.2.trans_lt hb.2⟩).ne').continuousAt.continuousWithinAt
  have bound (t : ℝ) (ht : t ∈ Ioo A.l b) :
      0<R (A.x t) ∧ deriv (flux A) t ≤ -(A.k t) * R (A.x t) * A.d t / 24 := by
    have tx := A.xi t (sub ht)
    have lo := A.increasing (Ioo_subset_Icc_self (sub ht)) (Ioo_subset_Icc_self hb) ht.2
    have coscomp : -(2:ℝ)/3 ≤ cos (A.x t) := by
      rw [←endcos]
      exact cos_le_cos_of_nonneg_of_le_pi tx.1.le (A.xi b hb).2.le lo.le
    have w := nonneg_tail A t (sub ht) (lo.le.trans_eq endx)
    have c := A.cmp t (Ioo_subset_Icc_self (sub ht))
    refine ⟨R_pos _ coscomp,?_⟩
    rw [(flux_deriv A t (A.kp t (sub ht)).ne').deriv]
    exact sub_le_self _ (div_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (h_nonneg _)) w) c) (sq_nonneg _))
  have anti : AntitoneOn (flux A) (Icc A.l b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) ct
    · rw [interior_Icc]
      intro t ht
      exact (flux_deriv A t (A.kp t (sub ht)).ne').differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨p,ub⟩ := bound t ht
      have k := A.kp t (sub ht)
      have d := A.dn t (Ioo_subset_Icc_self (sub ht))
      apply ub.trans
      rw [neg_mul,neg_mul,neg_div]
      exact neg_nonpos.mpr (by positivity)
  have vanish (t : ℝ) (ht : t ∈ Ioo A.l b) : flux A t=0 := by
    have t' := Ioo_subset_Icc_self ht
    exact le_antisymm ((anti ⟨le_rfl,hb.1.le⟩ t' ht.1.le).trans_eq left)
      (right.trans (anti t' ⟨hb.1.le,le_rfl⟩ ht.2.le))
  apply A.calibrate hb
  intro t ht
  have ev : flux A =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using vanish u hu
  obtain ⟨p,ub⟩ := bound t ht
  rw [((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ev).deriv] at ub
  have k := A.kp t (sub ht)
  apply le_antisymm _ (A.dn t (Ioo_subset_Icc_self (sub ht)))
  by_contra! d
  have pd := mul_pos (mul_pos k p) d
  linarith only [ub,pd]

end ClosedSimilarity.BernAdj
#print axioms ClosedSimilarity.BernAdj.arc_zero
