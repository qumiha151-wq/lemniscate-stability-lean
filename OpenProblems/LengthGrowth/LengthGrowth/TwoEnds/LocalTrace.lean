import LengthGrowth.TwoEnds.SideFields

/-! # The center trace and Volterra integral only see the uncut part of the field -/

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

variable {M : ArmModel a}
variable (P : SideWindows l w) (p : Time Free) (q : Time H) (u : Time E) (v : Time H)

theorem prim_local {f g : H} {s : ℝ} (h : 0 ≤ s)
    (k : ∀ᵐ x ∂half, x ≤ s → f x = g x) : prim f s = prim g s := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp k] with x hx p
  rw [uIoc_of_le h] at p
  exact hx p.1 p.2

theorem start_local {f g u v : H}
    (e : ∀ᵐ x ∂half, x ≤ 1 → f x = g x ∧ u x = v x) : start f u = start g v := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp e] with x hx p
  rw [uIoc_of_le zero_le_one] at p
  have k : prim u x = prim v x := prim_local p.1.le (by
    filter_upwards [e] with y hy r
    exact (hy (r.trans p.2)).2)
  rw [(hx p.1 p.2).1,k]

theorem tag_local {x y : LowJet}
    (e : ∀ᵐ r ∂half, r ≤ 1 → x 0 r = y 0 r ∧ x 1 r = y 1 r) :
    tag x = tag y := by
  change rep (x 0) (x 1) 0 = rep (y 0) (y 1) 0
  simp only [rep,start_local e,prim,intervalIntegral.integral_same]

theorem volterra_local (a : Profile) {x y : H} {s : ℝ}
    (h : ∀ᵐ r ∂half, r < s → x r = y r) :
    volterraPart a x s = volterraPart a y s := by
  apply integral_congr_ae
  filter_upwards [h] with r hr
  by_cases u : r < s
  · rw [hr u]
  have j : (s,r) ∉ Quarter.wedge := fun p => u p.2
  rw [Quarter.integralKernel,Quarter.triangle,indicator_of_notMem j,Complex.ofReal_zero,
    zero_mul,zero_mul]

theorem perturb_local (M : ArmModel a) {x y : LowJet} {s : ℝ} (h : 1 ≤ s)
    (e : ∀ᵐ r ∂half, ∀ i, r ≤ s → x i r = y i r) :
    ∀ᵐ r ∂half, r ≤ s → M.T x r = M.T y r := by
  have b : tag x = tag y := tag_local (by
    filter_upwards [e] with r hr p
    exact ⟨hr 0 (p.trans h),hr 1 (p.trans h)⟩)
  filter_upwards [M.formula x,M.formula y,e] with r u v eq hr
  have d : volterraPart a (x 0) r = volterraPart a (y 0) r := volterra_local a (by
    filter_upwards [e] with t ht k
    exact ht 0 (k.le.trans hr))
  rw [u,v,armDefect,armDefect,eq 0 hr,eq 1 hr,eq 2 hr,d,b]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.tag_local
#print axioms LengthGrowth.TwoEnds.volterra_local
#print axioms LengthGrowth.TwoEnds.perturb_local
