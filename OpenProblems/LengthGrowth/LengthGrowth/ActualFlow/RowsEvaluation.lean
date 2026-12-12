import LengthGrowth.ActualFlow.RowsDomain
import LengthGrowth.ActualFlow.RowsWeights
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows

set_option maxHeartbeats 700000

/-- Extend each evaluation to negative s by freezing it at the endpoint. -/
def atRow (i : Fin 4) (s : ℝ) : D →L[ℂ] ℂ where
  toFun d := rep (d.val i.castSucc) (d.val i.succ) (max s 0)
  map_add' _ _ := rep_add _ _ _ _ _ (le_max_right s 0)
  map_smul' c _ := rep_smul c _ _ _ (le_max_right s 0)
  cont := (rep_cont _ (le_max_right s 0)).comp
    ((coordL i.castSucc).continuous.prodMk (coordL i.succ).continuous)

theorem atRow_ae (i : Fin 4) (d : D) :
    (fun s => atRow i s d) =ᵐ[half] ⇑(d.val i.castSucc) := by
  filter_upwards [half_pos,d.property.1 i] with s hs he
  change rep _ _ (max s 0) = _
  rw [max_eq_left hs.le]
  exact he

theorem atRow_norm (i : Fin 4) (s : ℝ) : ‖atRow i s‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro d
  let f := d.val i.castSucc
  let g := d.val i.succ
  have e : rep f g =ᵐ[half] f := d.property.1 i
  have hf := (Lp.memLp f).ae_eq e.symm
  have eq : hf.toLp (rep f g) = f := Lp.ext (hf.coeFn_toLp.trans e)
  have ht := trace_bound hf (Lp.memLp g) (rep_ftc f g) (le_max_right s 0)
  rw [eq,Lp.toLp_coeFn] at ht
  rw [two_mul]
  exact ht.trans (add_le_add (coord_norm d _) (coord_norm d _))

theorem atRow_holder (i : Fin 4) (s t : ℝ) :
    ‖atRow i t - atRow i s‖ ≤ Real.sqrt |max t 0 - max s 0| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro d
  have h := holder (Lp.memLp (d.val i.succ)) (rep_ftc (d.val i.castSucc) (d.val i.succ))
    (le_max_right s 0) (le_max_right t 0)
  rw [Lp.toLp_coeFn] at h
  exact h.trans (mul_le_mul_of_nonneg_left (coord_norm d _) (Real.sqrt_nonneg _))

theorem atRow_continuous (i : Fin 4) : Continuous (atRow i) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  refine (tendsto_iff_norm_sub_tendsto_zero (f := atRow i) (b := atRow i s) (a := 𝓝 s)).mpr ?_
  refine squeeze_zero (fun t => norm_nonneg (atRow i t - atRow i s)) (atRow_holder i s) ?_
  have c : Continuous (fun t : ℝ => Real.sqrt |max t 0 - max s 0|) := by fun_prop
  simpa using c.tendsto s

theorem coefficient_compact (i : Fin 4) {b : ℝ → ℝ} {C : ℝ} (hb : Continuous b)
    (he : ∀ s : ℝ, 0 ≤ s → |b s| ≤ C * Real.exp (-(1/8)*s)) :
    ∃ T : D →L[ℂ] H, IsCompactOperator T ∧
      ∀ d : D, ⇑(T d) =ᵐ[half] fun s => (b s : ℂ) * d.val i.castSucc s := by
  obtain ⟨T,hT,ha⟩ := weighted_compact (atRow_continuous i) (atRow_norm i) hb he
  refine ⟨T,hT,fun d => ?_⟩
  filter_upwards [atRow_ae i d,ha d] with s es hs
  exact hs.trans (congrArg ((b s : ℂ) * ·) es)

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.coefficient_compact
