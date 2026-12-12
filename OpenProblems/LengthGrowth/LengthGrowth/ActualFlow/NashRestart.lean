import LengthGrowth.ActualFlow.MulticoverSharpLength
import LengthGrowth.ActualFlow.ForwardRescaling
import LengthGrowth.ActualFlow.NashDeficitTurn

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace LengthGrowth.ActualFlow.ForwardImmersion
variable (c : ForwardImmersion)

theorem offset_turn (hf : c.IsNormalFEF) {s : ℝ} (hs : 0 ≤ s) :
    arcTurn ((c.rescaled 1 s one_pos hs).position 0) 0 c.period =
      arcTurn (c.position 0) 0 c.period := by
  have eq : (c.rescaled 1 s one_pos hs).position 0=c.position s := by
    funext u
    rw [rescaled_position,zero_div,add_zero,one_smul]
  rw [eq,c.nash_material_turn_conserved hf hs]

theorem offset_product {s : ℝ} (hs : 0 ≤ s) :
    (c.rescaled 1 s one_pos hs).normalizedProduct 0=c.normalizedProduct s := by
  simp only [normalizedProduct,rescaled_length,rescaled_energy,zero_div,one_mul,add_zero,div_one]

theorem offset_limit {s C : ℝ} (hs : 0 ≤ s)
    (later : Tendsto (fun t => (c.rescaled 1 s one_pos hs).length t^4/t) atTop (𝓝 C)) :
    Tendsto (fun t => c.length t^4/t) atTop (𝓝 C) := by
  have ts : Tendsto (fun t:ℝ=>t-s) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-s) tendsto_id
  have rat : Tendsto (fun t:ℝ=>1-s/t) atTop (𝓝 1) := by
    simpa only [sub_zero,id_eq] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=s)).div_atTop tendsto_id)
  have lim := (later.comp ts).mul rat
  rw [mul_one] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop s] with t ht
  have ht' : 0<t := hs.trans_lt ht
  have neq:=sub_ne_zero.mpr ht.ne'
  simp only [Function.comp_apply,rescaled_length,one_pow,div_one,one_mul,add_sub_cancel]
  field_simp

/-- Once the normalized curvature variance tends to zero, the
multicover length theorem applies after a time translation. -/
theorem sharp_length_of_oscillation_limit (hf : c.IsNormalFEF)
    (turn : 6 ≤ c.initialAbsoluteTurning)
    (limit : Tendsto c.multicoverOscillation atTop (𝓝 0)) :
    Tendsto (fun t => c.length t^4/t) atTop (𝓝 (2*c.initialAbsoluteTurning^4)) := by
  obtain ⟨s,hs,small⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (limit.eventually_lt_const (by norm_num : (0:ℝ)<1))).exists
  let g := c.rescaled 1 s one_pos hs
  have eq : g.initialAbsoluteTurning=c.initialAbsoluteTurning :=
    congrArg abs (c.offset_turn hf hs)
  have cap : g.rootBending 0 ≤ g.initialAbsoluteTurning+3/5 := by
    have b := g.rootBending_sq (le_refl 0)
    have u : g.normalizedProduct 0=c.normalizedProduct s:=c.offset_product hs
    rw [u] at b
    rw [eq]
    unfold multicoverOscillation at small
    apply le_of_sq_le_sq _ (by linarith only [turn])
    linarith only [b,small,turn]
  have later := g.multicover_sharp_length_limit (c.rescaled_isNormalFEF hf _ _ _ _)
    (by rwa [eq]) cap
  rw [eq] at later
  exact c.offset_limit hs later

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.sharp_length_of_oscillation_limit
