import LengthGrowth.ActualFlow.RowsDomain

/-! Real-part projections on the forcing space and on the half-line graph
domain. The projection commutes with the primitive and the endpoint traces. -/

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows

private def rePart : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

def realH : H →L[ℝ] H := rePart.compLpL 2 half

theorem realH_ae (f : H) : ⇑(realH f) =ᵐ[half] fun s => Complex.ofReal (f s).re :=
  rePart.coeFn_compLp f

theorem realH_realH (f : H) : realH (realH f) = realH f := by
  apply Lp.ext
  filter_upwards [realH_ae (realH f), realH_ae f] with x h k
  rw [h, k, Complex.ofReal_re]

theorem realH_bound : ‖realH‖ ≤ 1 := by
  refine (rePart.norm_compLpL_le (p := 2) (μ := half)).trans ?_
  apply rePart.opNorm_le_bound zero_le_one
  intro z
  change ‖Complex.ofReal z.re‖ ≤ 1 * ‖z‖
  rw [Complex.norm_real, Real.norm_eq_abs, one_mul]
  exact Complex.abs_re_le_norm z

/-- The trace formula applies at every point, not just almost everywhere. -/
theorem rep_realH (f g : H) (h : rep f g =ᵐ[half] ⇑f) (s : ℝ) (hs : 0 ≤ s) :
    rep (realH f) (realH g) s = Complex.ofReal (rep f g s).re := by
  refine rep_eq _ _ (u := fun t => rePart (rep f g t)) (v := fun t => rePart (g t))
    ?_ (realH_ae g).symm ?_ s hs
  · filter_upwards [h, realH_ae f] with x hx he
    exact (congrArg rePart hx).trans he.symm
  · intro x y hx hxy
    rw [← map_sub, rep_ftc f g x y hx hxy,
      rePart.intervalIntegral_comp_comm (interval_L2 (Lp.memLp g) hx hxy).1]

private theorem real_member (d : D) : (fun i => realH (d.val i)) ∈ domain := by
  have hb (i : Fin 4) :
      boundary (fun j => realH (d.val j)) i = Complex.ofReal (boundary d.val i).re :=
    rep_realH _ _ (d.property.1 i) 0 le_rfl
  refine ⟨fun i => ?_, by rw [hb, d.property.2.1]; simp, by rw [hb, d.property.2.2]; simp⟩
  filter_upwards [half_pos, d.property.1 i, realH_ae (d.val i.castSucc)] with s hs he hu
  exact (rep_realH _ _ (d.property.1 i) s hs.le).trans ((congrArg rePart he).trans hu.symm)

def realD : D →L[ℝ] D :=
  (ContinuousLinearMap.pi fun i => realH.comp ((coordL i).restrictScalars ℝ)).codRestrict
    (domain.restrictScalars ℝ) real_member

theorem realD_val (d : D) (i : Fin 5) : (realD d).val i = realH (d.val i) := rfl

theorem realD_realD (d : D) : realD (realD d) = realD d := by
  exact Subtype.ext (funext fun i => realH_realH (d.val i))

theorem realD_bound : ‖realD‖ ≤ 1 := by
  apply realD.opNorm_le_bound zero_le_one
  intro d
  rw [one_mul]
  change ‖(realD d).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [realD_val]
  exact (realH.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) realH_bound).trans
    (coord_norm d i))

theorem realH_closed : IsClosed {f : H | realH f = f} :=
  isClosed_eq realH.continuous continuous_id

theorem realD_closed : IsClosed {d : D | realD d = d} :=
  isClosed_eq realD.continuous continuous_id

#print axioms realH_ae
#print axioms realD_val
#print axioms realH_realH
#print axioms realD_realD
#print axioms rep_realH
#print axioms realH_bound
#print axioms realD_bound
#print axioms realH_closed
#print axioms realD_closed

end LengthGrowth.RotatingFront.Rows
