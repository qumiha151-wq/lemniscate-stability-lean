import LengthGrowth.TwoEnds.CosineSystem

/-! # Two primitive identities up to the moving center and the outer ends -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

open Grid

def Integrated (J f g : ℝ → ℝ) :=
  ∀ s ∈ Icc (0:ℝ) 1, f s - f 0 = ∫ u in (0:ℝ)..s, J u * g u

theorem scale_integral {J K f g : ℝ → ℝ} (hl : 1 ≤ l)
    (k : ∀ u, K u = l*J (l*u))
    (e : ∀ r ∈ Icc 0 l, f r - f 0 = ∫ y in (0:ℝ)..r, J y*g y) :
    Integrated K (Arc.scale l f) (Arc.scale l g) := by
  intro s hs
  have j := zero_le_one.trans hl
  rw [Arc.scale,Arc.scale,mul_zero,e _ ⟨mul_nonneg j hs.1,mul_le_of_le_one_right j hs.2⟩,
    scaled_integral,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun u _ => by rw [Arc.scale,k,mul_assoc]

namespace Wing
variable (P : Wing l a.w η C)

def stored (x : Sources) (t s : ℝ) := P.full x t s + P.curvature x t s * P.slope x t s
def rowEnergy (x : Sources) (t s : ℝ) := energy (P.curvature x t s) (P.slope x t s)

theorem stored_eq (x : Sources) (k : Shape.Allowed (lengthAt l a.w t) (P.move x t)) (s : ℝ) :
    P.stored x t s - P.stored x t 0 =
      ∫ r in (0:ℝ)..s, P.J x t r * P.rowEnergy x t r := by
  rw [stored,stored,P.formula x k s,P.formula x k 0,intervalIntegral.integral_same]
  simp only [inside,rowEnergy]
  ring

end Wing

namespace Gauge.Strip
variable (S : Strip a η C)

theorem integrated (hx : S.In x) (ht : 0 ≤ t) :
    Integrated ((S.P.panel x).J t) (S.P.unitValue x t) (S.P.unitSlope x t) := by
  refine scale_integral (J := S.P.J x t) (f := S.P.curvature x t) (g := S.P.slope x t)
    (S.length t) (fun u => S.P.panel_jac x t u (S.length t)) ?_
  intro r hr
  have c := (S.curvature_cont hx).uncurry_left t
  have d := (S.spatial_cont hx).uncurry_left t
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 c.continuousOn
    (fun y hy => (S.P.derivative_curvature S.initial S.speed.le x ht (S.move hx t)
      ⟨hy.1.le,hy.2.le.trans hr.2⟩).hasDerivAt (Icc_mem_nhds hy.1 (hy.2.trans_le hr.2)))
    (d.intervalIntegrable _ _)).symm

theorem integrated_flux (hx : S.In x) (t : ℝ) :
    Integrated ((S.P.panel x).J t)
      (fun s => S.P.unitFlux x t s + S.P.unitValue x t s * S.P.unitSlope x t s)
      (fun s => Wing.energy (S.P.unitValue x t s) (S.P.unitSlope x t s)) :=
  scale_integral (J := S.P.J x t) (f := S.P.stored x t) (g := S.P.rowEnergy x t)
    (S.length t) (fun u => S.P.panel_jac x t u (S.length t))
    (fun s _ => S.P.stored_eq x ⟨S.length _,S.move hx _⟩ s)

end Gauge.Strip
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.integrated_flux
