import PenalizedMigration

noncomputable section
open Set MeasureTheory LengthGrowth.ActualFlow
open scoped ContDiff
namespace PenalizedMigration.JacobiPenalty

/-- Contribution to half the physical squared normal-variation energy:
the penalized Jacobi operator adds μ(D_s²z+k²z) and the changing
arclength measure adds -μ k²z²/2. -/
def density (μ : ℝ) (γ : ℝ→ℂ) (z : ℝ→ℝ) (u : ℝ) : ℝ :=
  (μ*z u*(arcDerivative γ (arcDerivative γ z) u+(curvature γ u)^2*z u)-
    μ*(curvature γ u)^2*(z u)^2/2)*speed γ u

def reduced (μ : ℝ) (γ : ℝ→ℂ) (z : ℝ→ℝ) (u : ℝ) : ℝ :=
  μ*((curvature γ u)^2*(z u)^2/2-(arcDerivative γ z u)^2)*speed γ u

theorem physical_increment {γ : ℝ→ℂ} {z : ℝ→ℝ} {P : ℝ} (μ : ℝ)
    (sm : ContDiff ℝ ∞ γ) (reg : ∀u,deriv γ u≠0) (hz : ContDiff ℝ ∞ z)
    (pg : Function.Periodic γ P) (pz : Function.Periodic z P) :
    (∫u in (0:ℝ)..P,density μ γ z u) = ∫u in (0:ℝ)..P,reduced μ γ z u := by
  let s := arcDerivative γ z
  let j := arcDerivative γ s
  let g := speed γ
  have cs : ContDiff ℝ ∞ s := arcDerivative_smooth sm reg hz
  have cj : Continuous j := (arcDerivative_smooth sm reg cs).continuous
  have ck := (curvature_smooth sm reg).continuous
  have cg : Continuous g := (speed_smooth sm reg).continuous
  have cz := hz.continuous
  have cs' := cs.continuous
  have ps := arcDerivative_periodic sm pg (hz.differentiable (by simp)) pz
  let B := fun u=>μ*z u*s u
  let dB := fun u=>μ*((s u)^2+z u*j u)*g u
  have d (u) : HasDerivAt B (dB u) u := by
    have d₁:=hasDerivAt_speed_smul_arcDerivative reg (hz.differentiable (by simp)) u
    have d₂:=hasDerivAt_speed_smul_arcDerivative reg (cs.differentiable (by simp)) u
    apply ((d₁.const_mul μ).mul d₂).congr_deriv
    change μ*(g u*s u)*s u+μ*z u*(g u*j u)=_
    dsimp [dB]; ring
  have dcont : Continuous dB := by dsimp only [dB]; fun_prop
  have equal : B P=B 0 := by
    have zp:=pz 0
    have sp:=ps 0
    simp only [zero_add] at zp sp
    dsimp [B,s]
    rw [zp,sp]
  have zero:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=P)
    (fun x _=>d x) (dcont.intervalIntegrable ..)
  rw [equal,sub_self] at zero
  have cr : Continuous (reduced μ γ z) := by
    change Continuous (fun u=>μ*((curvature γ u)^2*(z u)^2/2-(s u)^2)*g u)
    fun_prop
  calc (∫u in (0:ℝ)..P,density μ γ z u) = ∫u in (0:ℝ)..P,reduced μ γ z u+dB u := by
         apply intervalIntegral.integral_congr
         intro u _
         dsimp [density,reduced,dB,s,j,g]
         ring
       _ = _ := by rw [intervalIntegral.integral_add (cr.intervalIntegrable ..) (dcont.intervalIntegrable ..),zero,add_zero]

theorem physical_upper {γ : ℝ→ℂ} {z : ℝ→ℝ} {P μ K : ℝ}
    (sm : ContDiff ℝ ∞ γ) (reg : ∀u,deriv γ u≠0) (hz : ContDiff ℝ ∞ z)
    (pg : Function.Periodic γ P) (pz : Function.Periodic z P) (hP : 0≤P) (hμ : 0≤μ)
    (cap : ∀u∈Icc 0 P,|curvature γ u|≤K) :
    (∫u in (0:ℝ)..P,density μ γ z u) ≤
       (μ*K^2/2)*(∫u in (0:ℝ)..P,(z u)^2*speed γ u) := by
  rw [physical_increment μ sm reg hz pg pz,←intervalIntegral.integral_const_mul]
  have cz:=hz.continuous
  have ck:=(curvature_smooth sm reg).continuous
  have cg:=(speed_smooth sm reg).continuous
  have cs:=(arcDerivative_smooth sm reg hz).continuous
  have c₁ : Continuous (reduced μ γ z) := by unfold reduced; fun_prop
  have c₂ : Continuous (fun u=>(μ*K^2/2)*((z u)^2*speed γ u)) := by fun_prop
  apply intervalIntegral.integral_mono_on (μ:=volume) hP (c₁.intervalIntegrable ..) (c₂.intervalIntegrable ..)
  intro u hu
  have h:=pow_le_pow_left₀ (abs_nonneg (curvature γ u)) (cap u hu) 2
  rw [sq_abs] at h
  have w:=mul_le_mul_of_nonneg_right h (sq_nonneg (z u))
  have q:=mul_le_mul_of_nonneg_left
    (show (curvature γ u)^2*(z u)^2/2-(arcDerivative γ z u)^2≤K^2*(z u)^2/2 by
        linarith only [w,sq_nonneg (arcDerivative γ z u)]) hμ
  unfold reduced
  linarith only [mul_le_mul_of_nonneg_right q (speed_pos reg u).le]

end PenalizedMigration.JacobiPenalty
#print axioms PenalizedMigration.JacobiPenalty.physical_upper
