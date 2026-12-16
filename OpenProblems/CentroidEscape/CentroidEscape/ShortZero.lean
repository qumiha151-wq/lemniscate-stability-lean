import CentroidEscape.ShortMatch

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

def total (p : Three) := trace p (p 2) 6

theorem parameter_range {p : Three} (h : p ∈ Metric.closedBall seed (1/10^20)) :
    p ∈ window := Metric.closedBall_subset_closedBall (by norm_num [δ]) h

theorem genuine {p : Three} (h : p ∈ Metric.closedBall seed (1/10^20)) :
    0 < p 2 ∧ trace p 0 = shootingInitial p ∧
    ∀ t ∈ Icc 0 (p 2), HasDerivAt (trace p) (weightedField (trace p t)) t := by
  have b := parameter_range h
  have r : ‖p-seed‖ ≤ 1/10^20 := by rwa [← dist_eq_norm]
  have k := abs_le.mp ((param_lip (p:=p) (q:=seed)).trans r)
  rw [time_param] at k
  refine ⟨by linarith only [k.1,t_min],shootingFlow_zero _ _ _,fun t ht => ?_⟩
  have hs : t ∈ Icc 0 U := ⟨ht.1,ht.2.trans (time_in b).2⟩
  rw [← clippedField_eq (tracked b t hs)]
  exact shootingFlow_derivative U u_pos.le (shootingInitial p) hs

theorem total_error {p : Three} (h : p ∈ Metric.closedBall seed (1/10^20)) :
    |total p-nodeValue Center.v24 6| ≤ (8:ℝ)/10^14 := by
  have r : ‖p-seed‖ ≤ 1/10^20 := by rwa [← dist_eq_norm]
  have a := from_seed p (parameter_range h)
  have u := (norm_le_pi_norm _ (6:Fin 7)).trans center_result.2
  have v := (norm_le_pi_norm _ (6:Fin 7)).trans a
  rw [Real.norm_eq_abs,Pi.sub_apply] at u v
  refine (abs_sub_le (trace p (p 2) 6) (trace seed T 6) _).trans ?_
  linarith only [r,u,v]

theorem factor {p : Three} (h : p ∈ Metric.closedBall seed (1/10^20)) :
    5048248661035/10^13 < total p / p 2 ∧ total p / p 2 < 5048248661036/10^13 := by
  have r := abs_le.mp (total_error h)
  have m : nodeValue Center.v24 6 = (378365096320749419634974942393094333763689714:ℝ)/10^44 := by
    rw [nodeValue,show Center.v24 6 = 378365096320749419634974942393094333763689714 from rfl]
    norm_num [S]
  rw [m] at r
  have e : ‖p-seed‖ ≤ 1/10^20 := by rwa [← dist_eq_norm]
  have v := (norm_le_pi_norm _ (2:Fin 3)).trans e
  rw [Real.norm_eq_abs,Pi.sub_apply,time_param,abs_le] at v
  norm_num [T,stop,step,H,num,den] at v
  have a := (genuine h).1
  rw [lt_div_iff₀ a,div_lt_iff₀ a]
  constructor <;> linarith only [r.1,r.2,v.1,v.2]

end CentroidEscape.Short
#print axioms CentroidEscape.Short.genuine
#print axioms CentroidEscape.Short.total_error
#print axioms CentroidEscape.Short.factor
