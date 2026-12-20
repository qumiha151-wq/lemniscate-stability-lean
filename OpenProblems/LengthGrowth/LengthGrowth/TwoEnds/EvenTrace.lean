import LengthGrowth.TwoEnds.CommonWeight

/-! # Continuous even-domain evaluation with bounds from two adjacent coordinates -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge Quarter Matching
variable {a : Profile}

theorem compatible_bound {x : Jet} (hx : Compatible x) (i : Fin 4) {s : ℝ} (hs : 0 ≤ s) :
    ‖rep (x i.castSucc) (x i.succ) s‖ ≤ ‖x i.castSucc‖ + ‖x i.succ‖ := by
  let f := x i.castSucc
  let g := x i.succ
  have e : rep f g =ᵐ[half] f := hx i
  have hf := (Lp.memLp f).ae_eq e.symm
  have eq : hf.toLp (rep f g) = f := Lp.ext (hf.coeFn_toLp.trans e)
  have t := trace_bound hf (Lp.memLp g) (rep_ftc f g) hs
  rwa [eq,Lp.toLp_coeFn] at t

def evenRead (i : Fin 4) (s : ℝ) : E →L[ℂ] ℂ where
  toFun d := rep (d.val i.castSucc) (d.val i.succ) (max s 0)
  map_add' _ _ := rep_add _ _ _ _ _ (le_max_right s 0)
  map_smul' c _ := rep_smul c _ _ _ (le_max_right s 0)
  cont := (rep_cont _ (le_max_right s 0)).comp
    ((Edge.coord i.castSucc).continuous.prodMk (Edge.coord i.succ).continuous)

theorem evenRead_bound (i : Fin 4) (s : ℝ) : ‖evenRead i s‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro d
  rw [two_mul]
  exact (compatible_bound d.property.1 i (le_max_right s 0)).trans
    (add_le_add (coord_bound d _) (coord_bound d _))

theorem evenRead_continuous (i : Fin 4) : Continuous (evenRead i) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have b (t : ℝ) : ‖evenRead i t - evenRead i s‖ ≤ Real.sqrt |max t 0 - max s 0| := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro d
    have h := holder (Lp.memLp (d.val i.succ)) (rep_ftc (d.val i.castSucc) (d.val i.succ))
      (le_max_right s 0) (le_max_right t 0)
    rw [Lp.toLp_coeFn] at h
    exact h.trans (mul_le_mul_of_nonneg_left (coord_bound d _) (Real.sqrt_nonneg _))
  refine (tendsto_iff_norm_sub_tendsto_zero (f := evenRead i) (b := evenRead i s) (a := 𝓝 s)).mpr ?_
  refine squeeze_zero (fun t => norm_nonneg (evenRead i t - evenRead i s)) b ?_
  have c : Continuous (fun t : ℝ => Real.sqrt |max t 0 - max s 0|) := by fun_prop
  simpa using c.tendsto s

theorem evenRead_ae (i : Fin 4) (d : E) :
    (fun s => evenRead i s d) =ᵐ[half] ⇑(d.val i.castSucc) := by
  filter_upwards [half_pos,d.property.1 i] with s hs he
  change rep _ _ (max s 0) = _
  rw [max_eq_left hs.le]
  exact he

def centerValue : E →L[ℂ] ℂ := evenRead 0 0

theorem centerValue_eq (d : E) : centerValue d = boundary d.val 0 := by
  change rep _ _ (max (0:ℝ) 0) = _
  rw [max_self]
  rfl

theorem centerValue_bound (d : E) : ‖centerValue d‖ ≤ low d := by
  rw [centerValue_eq]
  exact (compatible_bound d.property.1 0 le_rfl).trans (le_add_of_nonneg_right (norm_nonneg _))

theorem centerValue_real (d : E) : centerValue (realE d) = Complex.ofReal (centerValue d).re := by
  rw [centerValue_eq,centerValue_eq]
  exact rep_realH _ _ (d.property.1 0) 0 le_rfl

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.compatible_bound
#print axioms LengthGrowth.TwoEnds.evenRead_continuous
#print axioms LengthGrowth.TwoEnds.centerValue_bound
#print axioms LengthGrowth.TwoEnds.centerValue_real
