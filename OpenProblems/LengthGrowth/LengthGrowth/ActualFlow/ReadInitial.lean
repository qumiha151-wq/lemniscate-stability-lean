import LengthGrowth.ActualFlow.ReadLow

/-! Exact closure for the continuous initial curvature representative.
The position depends only on the integrals of curvature over terminal
subintervals, which are unchanged by equality almost everywhere. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join
open Corrector

variable {a : Profile} {R η C K ρ M N : ℝ} {w v : ℝ → ℝ}

theorem read_position_congr {u k : ℝ → ℝ} (hR : 0 ≤ R) (he : u =ᵐ[endMeasure R] k) :
    position R u = position R k := by
  unfold position
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hR]
  intro x hx
  have hsub : volume.restrict (Ioc x R) ≤ endMeasure R :=
    Measure.restrict_mono (Ioc_subset_Ioc hx.1 le_rfl) le_rfl
  have hp : phase R u x = phase R k x := by
    rw [phase, phase, intervalIntegral.integral_of_le hx.2, intervalIntegral.integral_of_le hx.2]
    exact integral_congr_ae (ae_mono hsub he)
  exact congrArg Real.cos hp

namespace Response

theorem path_one {k : ℝ → ℝ} (P : Response a R η C K ρ k w v)
    (m : Modes R M N a.w η w v) (g : Forcing) (t : ℝ) :
    ContDiff ℝ 1 (P.path g 0 t) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (P.path_deriv m g t x).differentiableAt, ?_⟩
  rw [show deriv (P.path g 0 t) = P.path g 1 t from funext fun x => (P.path_deriv m g t x).deriv]
  exact (P.path_cont m g 1).uncurry_left t

theorem path_initial_ae {k : ℝ → ℝ} (P : Response a R η C K ρ k w v)
    (hR : 1 ≤ R) (hw : 0 ≤ a.w) (g : Forcing) :
    k + P.path g 0 0 =ᵐ[endMeasure R] P.initialK g := by
  have ht := (P.read_all hR hw g (t := 0) le_rfl).value
  have hl : lengthAt R a.w 0 = R := by simp [lengthAt]
  rw [hl] at ht
  filter_upwards [ht] with x hx
  simp only [Pi.add_apply, path, readLow, if_true, hl, hx, mul_zero, Real.exp_zero,
    one_mul, modeJet, initialK, startFn]
  change k x + ((P.U g 0 0 x).re + ((P.z g).1 * fastSpace w R a.w 0 0 x +
    ((P.z g).2 - C * (P.z g).1) * spaceTerm v R a.w 0 0 x)) = _
  simp only [fastSpace, spaceTerm, iteratedDeriv_zero, add_assoc]

theorem path_initial (P : Response a R η C K ρ (truncated a R) w v)
    (m : Modes R M N a.w η w v) (hR : 1 ≤ R) (hw : 0 ≤ a.w)
    (g : Forcing) (hg : smallForce R ρ g) :
    let k := truncated a R + P.path g 0 0
    ContDiff ℝ 1 k ∧ k =ᵐ[endMeasure R] P.initialK g ∧
    (∫ x in (0:ℝ)..R, k x) = (∫ x in (0:ℝ)..R, truncated a R x) ∧
    position R k = 0 ∧ Nonempty (InitialLoop R k) := by
  let k := truncated a R + P.path g 0 0
  have hk : ContDiff ℝ 1 k :=
    ((truncated_smooth a R).of_le (by simp : (1 : WithTop ENat) ≤ _)).add (P.path_one m g 0)
  have he : k =ᵐ[endMeasure R] P.initialK g := P.path_initial_ae hR hw g
  have hl := zero_le_one.trans hR
  have hpos : position R k = 0 := (read_position_congr hl he).trans (P.closes g hg).2.2
  refine ⟨hk, he, ?_, hpos, initial_loop hR (hk.continuous.intervalIntegrable 0 R) hpos⟩
  refine Eq.trans (b := ∫ x in (0:ℝ)..R, P.initialK g x) ?_ (P.closes g hg).2.1
  rw [intervalIntegral.integral_of_le hl, intervalIntegral.integral_of_le hl]
  exact integral_congr_ae he

end Response
end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.read_position_congr
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.path_one
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.path_initial_ae
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.path_initial
