import LengthGrowth.TwoEnds.PairedSolution

/-! # Zero extension and the true spatial L² norm on a finite arm -/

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

theorem restrict_arm (A : ℝ) : half.restrict (Iio A) = volume.restrict (Ioc 0 A) := by
  rw [show half = volume.restrict (Ioi (0:ℝ)) by rfl,Measure.restrict_restrict measurableSet_Iio,
    inter_comm,Ioi_inter_Iio,Measure.restrict_congr_set Ioo_ae_eq_Ioc]

theorem half_energy (g : H) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂half := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

def OnArm (A : ℝ) (g : H) (v : ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂half, x < A → g x = (v x : ℂ)

theorem OnArm.cost (h : OnArm A g v) (p : 0 ≤ A) :
    IntervalIntegrable (fun x => v x ^ 2) volume 0 A ∧ squareCost A v ≤ ‖g‖ ^ 2 := by
  have b := (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
  have e : (fun x => v x ^ 2) =ᵐ[half.restrict (Iio A)] (fun x => ‖g x‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_Iio] with x h₁ h₂
    rw [h₁ h₂,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le p,IntegrableOn,← restrict_arm]
    exact (b.integrableOn).congr e.symm
  · rw [squareCost,intervalIntegral.integral_of_le p,← restrict_arm,integral_congr_ae e,
      half_energy]
    exact setIntegral_le_integral b (Eventually.of_forall fun _ => sq_nonneg _)

theorem padded (h : Continuous v) (p : 0 ≤ A) :
    ∃ g : H, OnArm A g v ∧ ‖g‖^2 = squareCost A v := by
  let f := fun x => (v x : ℂ)
  have m : MemLp f 2 (half.restrict (Iio A)) := by
    rw [restrict_arm]
    apply MemLp.ofReal
    rw [memLp_two_iff_integrable_sq h.aestronglyMeasurable]
    exact ((h.pow 2).intervalIntegrable (μ := volume) 0 A).1
  have k := (memLp_indicator_iff_restrict measurableSet_Iio).mpr m
  refine ⟨k.toLp _,?_,?_⟩
  · filter_upwards [k.coeFn_toLp] with x e hx
    rw [e,indicator_of_mem (mem_Iio.mpr hx)]
  rw [half_energy,squareCost,intervalIntegral.integral_of_le p,← restrict_arm,
    ← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards [k.coeFn_toLp] with x e
  rw [e]
  by_cases hx : x ∈ Iio A
  · rw [indicator_of_mem hx,indicator_of_mem hx,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,norm_zero,zero_pow (by decide)]

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.OnArm.cost
#print axioms LengthGrowth.TwoEnds.Cut.padded
