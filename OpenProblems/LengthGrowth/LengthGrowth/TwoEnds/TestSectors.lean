import LengthGrowth.TwoEnds.AllTimeTrace

/-! # Passing real test functions through the two-sector reconstruction -/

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

theorem sector_test {f g : ℝ → H} {u : ℝ → Whole}
    (e : u =ᵐ[volume] fun t => sectors (f t,g t))
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (s : HasCompactSupport φ) :
    (∫ t, φ t • u t) = sectors ((∫ t, φ t • f t),(∫ t, φ t • g t)) := by
  let k (t : ℝ) := (φ t • f t,φ t • g t)
  have i : Integrable k volume := (integrable_test hf hφ s).prodMk (integrable_test hg hφ s)
  have p : (∫ t, k t) = ((∫ t, φ t • f t),(∫ t, φ t • g t)) :=
    Prod.ext ((ContinuousLinearMap.fst ℂ H H).integral_comp_comm i).symm
      ((ContinuousLinearMap.snd ℂ H H).integral_comp_comm i).symm
  rw [← p]
  refine Eq.trans ?_ (sectors.toContinuousLinearMap.integral_comp_comm i)
  apply integral_congr_ae
  filter_upwards [e] with t h
  rw [h]
  exact (sectors.toContinuousLinearMap.map_smul_of_tower (φ t) (f t,g t)).symm

def WholeWeak (u v : ℝ → Whole) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ t, deriv φ t • u t) = -(∫ t, φ t • v t)

theorem reconstruct_weak {f g v w : ℝ → H} {x y : ℝ → Whole}
    (hx : x =ᵐ[volume] fun t => sectors (f t,g t))
    (hy : y =ᵐ[volume] fun t => sectors (v t,w t))
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hv : MemLp v 2 volume) (hw : MemLp w 2 volume)
    (u : Weak f v) (r : Weak g w) : WholeWeak x y := by
  intro φ h s
  rw [sector_test hx hf hg (h.continuous_deriv (by exact WithTop.coe_le_coe.mpr le_top)) s.deriv,
    sector_test hy hv hw h.continuous s,u φ h s,r φ h s,← map_neg]
  rfl

theorem eval_smul (M : ArmModel a) (r : ℝ) (f : LineJet) :
    M.eval (r • f) = r • M.eval f := by
  have e : extract (r • f) = r • extract f := by
    apply Prod.ext
    · funext i
      change (lineCoordinates.symm.toContinuousLinearMap (r • f i)).1 =
        (r • lineCoordinates.symm.toContinuousLinearMap (f i)).1
      rw [ContinuousLinearMap.map_smul_of_tower]
    · funext i
      change (-1:ℂ)^i.val • (lineCoordinates.symm.toContinuousLinearMap (r • f i)).2 =
        r • ((-1:ℂ)^i.val • (lineCoordinates.symm.toContinuousLinearMap (f i)).2)
      rw [ContinuousLinearMap.map_smul_of_tower,Prod.smul_snd,smul_comm]
  rw [ArmModel.eval,e,M.line.map_smul_of_tower]
  rfl

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.sector_test
#print axioms LengthGrowth.TwoEnds.reconstruct_weak
#print axioms LengthGrowth.TwoEnds.eval_smul
