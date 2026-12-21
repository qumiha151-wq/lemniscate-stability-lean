import LengthGrowth.TwoEnds.IntervalNorm

/-! # Construct the three low entries and recover the classical origin value -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Quarter
namespace Cut
variable {A s : ℝ}

open LengthGrowth.Inflections
variable {u v : ℝ → ℝ}

variable {d : LowJet} {g : H}

theorem origin_padded (p : 1 < A) (h : ContDiff ℝ 1 v) (b : OnArm A (d 0) v)
    (c : OnArm A (d 1) (deriv v)) : tag d = (v 0 : ℂ) := by
  have k (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
      prim (d 1) x = Complex.ofReal (v x - v 0) := by
    have e := (contDiff_one_iff_deriv.mp h).2
    rw [prim,← intervalIntegral.integral_deriv_eq_sub (fun r _ => h.differentiable_one r)
      (e.intervalIntegrable 0 x),← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp c] with r hr u
    rw [uIoc_of_le hx.1.le] at u
    exact hr u.1 (u.2.trans_lt (hx.2.trans_lt p))
  have j : (∫ x in (0:ℝ)..1, d 0 x - prim (d 1) x) = ∫ _ : ℝ in 0..1, (v 0 : ℂ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp b] with x hh u
    rw [uIoc_of_le zero_le_one] at u
    rw [k x u,hh u.1 (u.2.trans_lt p),Complex.ofReal_sub,sub_sub_cancel]
  change rep (d 0) (d 1) 0 = _
  rw [rep,start,j,intervalIntegral.integral_const,prim,intervalIntegral.integral_same]
  simp

def sobolev (A : ℝ) (v : ℝ → ℝ) :=
  Real.sqrt (squareCost A v + squareCost A (deriv v) + squareCost A (deriv (deriv v)))

theorem represent (h : ContDiff ℝ 2 v) (p : 1 < A) :
    ∃ d, Represents A d v ∧ ‖d‖ ≤ sobolev A v := by
  have u : ContDiff ℝ 1 v := h.of_le (by norm_num)
  have w : ContDiff ℝ 1 (deriv v) := (show ContDiff ℝ (1+1) v from h.of_le (by norm_num)).deriv'
  have b := zero_le_one.trans p.le
  obtain ⟨g,i,r⟩ := padded h.continuous b
  obtain ⟨j,k,s⟩ := padded w.continuous b
  obtain ⟨f,n,z⟩ := padded (contDiff_one_iff_deriv.mp w).2 b
  let d : LowJet := ![g,j,f]
  refine ⟨d,⟨origin_padded (d := d) p u i k,?_⟩,?_⟩
  · filter_upwards [i,k,n] with x y t q e
    exact ⟨y e,t e,q e⟩
  rw [sobolev,← r,← s,← z]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  fin_cases a <;> simp [d] <;> nlinarith [sq_nonneg ‖g‖,sq_nonneg ‖j‖,sq_nonneg ‖f‖]

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.origin_padded
#print axioms LengthGrowth.TwoEnds.Cut.represent
