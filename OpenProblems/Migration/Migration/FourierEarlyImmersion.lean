import Migration.FourierEarlyAngular
import Migration.FourierImmersionDilation

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare
open FourierWitness Flow RestartTube

/-- The first two angular derivatives suffice for the early scalar estimate
on the actual circumference of a regular constant-speed immersion. -/
theorem immersion (c E ρ : ℝ) (clock : 0<c ∧ c≤1/160) (ecap : E≤11)
    (γ T : ℝ→ℂ) (v w j V W z d e : ℝ→ℝ) (frame : AngularSlice γ T v w ρ)
    (dj : ∀x,HasDerivAt w (j x) x) (cj : Continuous j)
    (vper : v (2*Real.pi)=v 0) (wper : w (2*Real.pi)=w 0)
    (ref : ∀x∈Set.Icc 0 (2*Real.pi),earlyPotential (c*V x) (c^2*W x)+1/100≤E)
    (near : ∀x∈Set.Icc 0 (2*Real.pi),|v x-V x|≤1/64 ∧ |w x-W x|≤5/2)
    (dz : ∀u,HasDerivAt z (d u) u) (dd : ∀u,HasDerivAt d (e u) u) (ce : Continuous e)
    (pz : z (2*Real.pi*ρ)=z 0) (pd : d (2*Real.pi*ρ)=d 0) :
    (∫u in (0:ℝ)..2*Real.pi*ρ,(ρ*c)^4*squareForm 0 (curvature γ (u/ρ))
      (curvatureGradient γ (u/ρ)) (curvatureSecond γ (u/ρ)) (z u) (d u) (e u))≤
      E*∫u in (0:ℝ)..2*Real.pi*ρ,(z u)^2 := by
  let a:=ρ*c
  let k:=fun u=>v (u/ρ)/ρ
  let g:=fun u=>w (u/ρ)/ρ^2
  let f:=fun u=>j (u/ρ)/ρ^3
  have ha : 0<a := mul_pos frame.radius clock.1
  have coordinate (u : ℝ) : HasDerivAt (fun y:ℝ=>y/ρ) (1/ρ) u := (hasDerivAt_id u).div_const ρ
  have dk (u) : HasDerivAt k (g u) u := by
    apply (((frame.turnDeriv (u/ρ)).comp u (coordinate u)).div_const ρ).congr_deriv
    dsimp [g];ring
  have dg (u) : HasDerivAt g (f u) u := by
    apply (((dj (u/ρ)).comp u (coordinate u)).div_const (ρ^2)).congr_deriv
    dsimp [f];ring
  have cf : Continuous f := (cj.comp (continuous_id.div_const ρ)).div_const _
  have cap (u) (hu : u∈Set.Icc 0 (2*Real.pi*ρ)) : earlyPotential (k u) (g u)≤E/a^4 := by
    have hx : u/ρ∈Set.Icc 0 (2*Real.pi) := ⟨div_nonneg hu.1 frame.radius.le,(div_le_iff₀ frame.radius).mpr hu.2⟩
    obtain ⟨h₁,h₂⟩:=near (u/ρ) hx
    obtain ⟨q₁,q₂⟩:=angular_errors clock h₁ h₂
    have estimate:=early_potential_perturbed (ref (u/ρ) hx) ecap q₁ q₂
    apply (le_div_iff₀ (pow_pos ha 4)).mpr
    calc
      _ = earlyPotential (c*v (u/ρ)) (c^2*w (u/ρ)) := by
        unfold earlyPotential;dsimp [k,g,a];field_simp [frame.radius.ne']
      _ ≤ _ := estimate
  have old:=early_integral (E/a^4) (2*Real.pi*ρ) (mul_nonneg (by positivity) frame.radius.le)
    k g f z d e dk dg cf dz dd ce
    (by dsimp [k];rw [mul_div_cancel_right₀ _ frame.radius.ne',zero_div,vper])
    (by dsimp [g];rw [mul_div_cancel_right₀ _ frame.radius.ne',zero_div,wper]) pz pd cap
  have bound:=mul_le_mul_of_nonneg_left old (pow_nonneg ha.le 4)
  rw [←mul_assoc,mul_div_cancel₀] at bound
  · rw [Physical448to453.curvature_second_of_frame frame dj,
      show curvatureGradient γ=(fun x=>w x/ρ^2) from funext (fun x=>(frame.components x).2),
      show curvature γ=(fun x=>v x/ρ) from funext (fun x=>(frame.components x).1),
      intervalIntegral.integral_const_mul]
    exact bound
  · exact pow_ne_zero _ ha.ne'

end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.immersion
