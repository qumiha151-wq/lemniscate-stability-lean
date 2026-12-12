import LengthGrowth.ActualFlow.PassDot
import LengthGrowth.ActualFlow.PassSmooth
import LengthGrowth.ActualFlow.PassCancel
import LengthGrowth.ActualFlow.PassOperator
import LengthGrowth.ActualFlow.PassEnergyBase
import LengthGrowth.ActualFlow.BellOutcome

/-! The solution now lives on a time-independent interval. No load,
reference profile or moving cutoff occurs in the transformed PDE. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
variable {D J F T : ℝ}

namespace ReadFamily

variable (S : ReadFamily a R D η K M N J ρ F T)
variable {g j : Forcing} {t : ℝ}

theorem unitValue (g : Forcing) (t z : ℝ) :
    S.unitJet g t 0 z = S.background g t z + fixedValue R a.w (S.init.P.pathJet g) t z :=
  passJet_zero a _ _ (S.init.P.pathJet g t) z

theorem unitSpatial (hg : readBall a R D η K M N J ρ g) (t z : ℝ) :
    let L := lengthAt R a.w t
    let b := S.offset g t
    restore a L b (S.u g t) ((L+b)*z) = S.unitJet g t 0 z := by
  have hl := (by norm_num : (1:ℝ) ≤ 2).trans (S.domain.ready.long t)
  have hm := stretch_pos hl ((S.law hg).small t)
  dsimp only
  rw [restore_eq,Pi.add_apply,physical,unitJet,passJet_zero]
  congr 1
  rw [← stretch_mul hl, mul_assoc, mul_div_cancel_left₀ _ hm.ne']
  rfl

theorem unitSlope (g : Forcing) (t z : ℝ) :
    HasDerivAt (S.unitJet g t 0) (S.unitJet g t 1 z) z := by
  let L := lengthAt R a.w t
  let l := L + S.offset g t
  have hk := ((truncated_smooth a l).differentiable (by simp) (l*z)).hasDerivAt
  have he := (hk.comp z ((hasDerivAt_id' z).const_mul l)).add
    ((S.init.P.path_deriv S.init.modes g t (L*z)).comp z ((hasDerivAt_id' z).const_mul L))
  have hx : S.unitJet g t 0 = fun y => truncated a l (l*y) + S.u g t (L*y) :=
    funext (fun y => passJet_zero a _ _ (S.init.P.pathJet g t) y)
  rw [hx]
  refine he.congr_deriv ?_
  change deriv (truncated a l) (l*z) * (l*1) + S.ux g t (L*z) * (L*1) =
    l^(1:ℕ)*iteratedDeriv 1 (truncated a l) (l*z) + L^(1:ℕ)*S.ux g t (L*z)
  rw [iteratedDeriv_one]
  ring

theorem unitLength (hg : readBall a R D η K M N J ρ g) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (actualQuarter a R (S.offset g))
      (-fixedDrift (actualQuarter a R (S.offset g) t) (S.unitJet g t) 1) t := by
  have he := pass_drift (S.unitSlope g t) (zero_lt_one.trans_le (S.quarter_one hg t))
    (S.unitSpatial hg t) 1
  rw [mul_one] at he
  rw [← he]
  exact S.quarter_derivative hg ht

theorem unitRead (ha : Matching.Front a) (hg : readBall a R D η K M N J ρ g) :
    ReadSolution 1 0 (S.unitJet g) (S.unitDot g) := by
  have hs := S.spatial g
  refine ⟨S.unitJet_meas hg,S.unitDot_meas hg,S.unitJet_cont hg 0 (by decide),
    S.unitJet_cont hg 1 (by decide),?_,?_,?_⟩
  · filter_upwards [hs.space] with t ht
    rw [show lengthAt 1 0 t = 1 by simp [lengthAt]]
    exact ht.pass_slice ha (S.domain.ready.long t) ((S.law hg).small t)
  · intro t
    rw [show lengthAt 1 0 t = 1 by simp [lengthAt]]
    exact S.unitDot_mem hg t
  have he := pass_smooth (hs.fixed_weak S.domain.long S.domain.ready.speed.le)
    (S.background_cont hg) (S.bgRate_cont hg) (S.background_deriv hg)
  have hv : (fun t z => S.unitJet g t 0 z) =
      fixedValue R a.w (S.init.P.pathJet g) + S.background g := by
    funext t z
    rw [S.unitValue,add_comm]
    rfl
  rw [hv]
  exact he

theorem unitEquation (ha : Matching.Front a) (hg : S.solves (1/R) g) :
    ∀ᵐ t ∂half, S.unitDot g t =ᵐ[endMeasure 1]
      fixedRhs (actualQuarter a R (S.offset g) t) (S.unitJet g t) := by
  have hb := hg.2.2.1
  filter_upwards [half_pos,(S.spatial g).space,hg.2.2.2.1.2] with t ht hs hp
  have hl := S.domain.ready.long t
  have hc := (S.law hb).small t
  have hd := hs.cancel ha hl hc (q := S.q g t) hp
  have hu : ReadSlice 1 (S.unitJet g t) := hs.pass_slice ha hl hc
  have he := hu.rhs_pull (zero_lt_one.trans_le (S.quarter_one hb t)) (S.unitSpatial hb t)
  filter_upwards [hd,he] with z hx hy
  rw [unitDot,Pi.add_apply,Pi.add_apply,S.bgRate_eq hb t ht.le]
  exact hx.trans hy

end ReadFamily

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.unitLength
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.unitRead
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.unitEquation
