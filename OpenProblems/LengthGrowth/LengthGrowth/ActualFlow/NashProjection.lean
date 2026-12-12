import LengthGrowth.ActualFlow.NashDeficitTurn

noncomputable section

section
open MeasureTheory
namespace LengthGrowth.ClosedFrenetCurve

/-- Exact projection on four times the signed mean minus curvature. -/
theorem joint_force_projection (c : ClosedFrenetCurve) (μ : ℝ)
    (mean : (∫x in 0..c.period,c.curvature x)=c.period*μ)
    :
    let B:=2*c.energy
    let weight:=c.energy/(2*c.period)
    let J:=∫x in 0..c.period,c.curvature x*c.force x
    let C:=∫x in 0..c.period,c.curvature x^3
    (2*μ*C-J-weight*(4*c.period*μ^2-B))^2 ≤ (8*c.period*μ^2+B)*(weight^2*B + (c.period*c.dissipation-c.energy*J)/c.period) := by
  dsimp only
  let weight:=c.energy/(2*c.period)
  let g:=fun s=>4*μ-c.curvature s
  have hp:=c.period_pos
  have ck:=c.curvature_continuous
  have cf:=c.force_continuous
  have cg : Continuous g:=continuous_const.sub ck
  have eb' : (∫s in 0..c.period,c.curvature s^2)=2*c.energy := by unfold energy;ring
  have ball:=c.growthResidual_square
  change (∫s in 0..c.period,c.growthResidual s^2)=
    c.dissipation-2*weight*(∫s in 0..c.period,c.curvature s*c.force s)+weight^2*(2*c.energy) at ball
  have gs : (∫s in 0..c.period,g s^2)=8*c.period*μ^2+2*c.energy := by
    calc
      _ = ∫s in 0..c.period,(4*μ)^2-(8*μ)*c.curvature s+c.curvature s^2 := by
        apply intervalIntegral.integral_congr;intro s _;dsimp [g];ring
      _ = _ := by
        simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
          [intervalIntegral.integral_add,intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
           intervalIntegral.integral_const,sub_zero,smul_eq_mul,mean,eb']
        ring
  have gp : (∫s in 0..c.period,g s*c.growthResidual s)=
      2*μ*(∫s in 0..c.period,c.curvature s^3)-(∫s in 0..c.period,c.curvature s*c.force s)-
      weight*(4*c.period*μ^2-2*c.energy) := by
    calc
      _ = ∫s in 0..c.period,(4*μ)*c.force s-c.curvature s*c.force s-
          (4*μ*weight)*c.curvature s+weight*c.curvature s^2 := by
        apply intervalIntegral.integral_congr;intro s _;dsimp [g,weight,growthResidual];ring
      _ = _ := by
        simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
          [intervalIntegral.integral_add,intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
           mean,eb',c.bending_force_mean]
        ring
  have cs:=interval_integral_mul_sq_le cg c.growthResidual_continuous hp.le
  rw [gp,gs] at cs
  rw [ball] at cs
  convert cs using 1
  dsimp only [weight]
  field_simp
  ring

end LengthGrowth.ClosedFrenetCurve
end
#print axioms LengthGrowth.ClosedFrenetCurve.joint_force_projection
