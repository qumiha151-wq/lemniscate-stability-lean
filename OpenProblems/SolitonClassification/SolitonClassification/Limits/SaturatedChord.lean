import SolitonClassification.Limits.ClosedDiameter

/-! # Rigidity of a unit-speed bound with two fixed endpoints -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem between {z u : ℂ} {d r : ℝ} (hd : 0<d) (j : ‖u‖=1)
    (h : dist z ((d:ℂ)*u) ≤ d-r) (k : dist z (-((d:ℂ)*u)) ≤ d+r) :
    z=(r:ℂ)*u := by
  have l := pow_le_pow_left₀ dist_nonneg h 2
  have m := pow_le_pow_left₀ dist_nonneg k 2
  have i : 0≤d-r := dist_nonneg.trans h
  have v : 0≤d+r := dist_nonneg.trans k
  rw [dist_eq_norm_sub,←Complex.real_smul,norm_sub_sq_real,real_inner_smul_right,
    norm_smul,j,mul_one,Real.norm_eq_abs,sq_abs] at l
  rw [dist_eq_norm_sub,←Complex.real_smul,norm_sub_sq_real,inner_neg_right,
    real_inner_smul_right,norm_neg,norm_smul,j,mul_one,Real.norm_eq_abs,sq_abs] at m
  apply sub_eq_zero.mp
  rw [←norm_eq_zero]
  have e : ‖z-(r:ℂ)*u‖^2≤0 := by
    rw [←Complex.real_smul,norm_sub_sq_real,real_inner_smul_right,norm_smul,j,
      mul_one,Real.norm_eq_abs,sq_abs]
    apply nonpos_of_mul_nonpos_right _ hd
    linarith [mul_le_mul_of_nonneg_left l v,mul_le_mul_of_nonneg_left m i]
  nlinarith

def recovery (Y W : ℝ → ℂ) := ∀ t ∈ Icc halfTime (halfTime+2*D),
  Y t=((halfTime+D-t:ℝ):ℂ)*W 0 ∧ W t=0

namespace ClosedTrace
variable {Y W : ℝ → ℂ} {L s t : ℝ} (a : ClosedTrace Y W L)
include a


theorem unit_return (e : L=minLength) (h : Straight Y W)
    (i : t∈Icc halfTime (halfTime+2*D)) :
    Y t=((halfTime+D-t:ℝ):ℂ)*W 0 := by
  have m := a.chord t halfTime
  rw [h.ends.1,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr i.1)] at m
  have n := a.chord t (-halfTime+L)
  rw [a.yp,h.ends.2,Real.dist_eq,e,minLength,
    abs_of_nonpos (by linarith [i.2] : t-(-halfTime+2*(halfTime+D)) ≤ 0)] at n
  exact between D_pos a.peak (by linarith) (by linarith)

theorem equality (e : L=minLength) : Straight Y W ∧ recovery Y W := by
  have h := a.classify.resolve_left (fun k => by linarith [a.ellipse_lower k,length_gap])
  have v : Ioo halfTime (halfTime+2*D) ⊆ {u | W u=0} := by
    intro t i
    change W t=0
    by_contra q
    have d : HasDerivAt Y (-(W 0)) t := by
      have j := ((hasDerivAt_id' t).const_sub (halfTime+D)).ofReal_comp.mul_const (W 0)
      rw [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] at j
      apply j.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds i.1 i.2] with x hx
      exact a.unit_return e h (Ioo_subset_Icc_self hx)
    have g := a.speed (norm_pos_iff.mpr q)
    rw [d.deriv,norm_neg,a.peak] at g
    exact gamma_lt_one.ne g.symm
  have b := closure_minimal v (isClosed_eq a.wc continuous_const)
  rw [closure_Ioo (by linarith [D_pos] : halfTime≠halfTime+2*D)] at b
  exact ⟨h,fun t i => ⟨a.unit_return e h i,b i⟩⟩
end ClosedTrace

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.between
#print axioms ClosedSimilarity.Limits.ClosedTrace.equality
