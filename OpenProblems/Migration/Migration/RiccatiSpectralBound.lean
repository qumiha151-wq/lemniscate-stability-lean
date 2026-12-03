import Migration.NormalJacobiTwoDerivatives

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi

/-- Diagonal and off-diagonal entries used by the normalized periodic witness.
The differentiation variable is arclength in its Riccati units. -/
def riccati00 (k w j c₁ b : ℝ) := 1+3*w^2+(7/2)*k*j+(5/4)*k^4+c₁-b^2
def riccati11 (k a₁ b a : ℝ) := -(5/2)*k^2+a₁+2*b-a^2
def riccati01 (b₁ c b a : ℝ) := b₁+c-b*a

theorem riccati_margin {q₀ q₁ r m u v : ℝ} (h₀ : m+|r|≤q₀) (h₁ : m+|r|≤q₁) :
    m*(u^2+v^2) ≤ q₀*u^2+2*r*u*v+q₁*v^2 := by
  have h:=neg_abs_le (r*(u*v))
  rw [abs_mul,abs_mul] at h
  have y:=mul_nonneg (abs_nonneg r) (sq_nonneg (|u|-|v|))
  nlinarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg u),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg v),h,y,
    congrArg (fun z=>|r| * z) (sq_abs u),congrArg (fun z=>|r| * z) (sq_abs v)]

/-- A continuum spectral certificate. The margin remains available for a
subsequent curvature/curvature-gradient perturbation. -/
theorem periodic_riccati_bound
    (k w j z z₁ z₂ c c₁ b b₁ a a₁ : ℝ → ℝ) {L m : ℝ} (hL : 0 ≤ L)
    (dc : ∀s,HasDerivAt c (c₁ s) s) (db : ∀s,HasDerivAt b (b₁ s) s)
    (da : ∀s,HasDerivAt a (a₁ s) s) (dz : ∀s,HasDerivAt z (z₁ s) s)
    (dz₁ : ∀s,HasDerivAt z₁ (z₂ s) s)
    (ck : Continuous k) (cw : Continuous w) (cj : Continuous j)
    (cz₂ : Continuous z₂) (cc₁ : Continuous c₁) (cb₁ : Continuous b₁) (ca₁ : Continuous a₁)
    (pc : c L=c 0) (pb : b L=b 0) (pa : a L=a 0)
    (pz : z L=z 0) (pz₁ : z₁ L=z₁ 0)
    (h₀ : ∀s∈Set.Icc 0 L,m+|riccati01 (b₁ s) (c s) (b s) (a s)| ≤ riccati00 (k s) (w s) (j s) (c₁ s) (b s))
    (h₁ : ∀s∈Set.Icc 0 L,m+|riccati01 (b₁ s) (c s) (b s) (a s)| ≤ riccati11 (k s) (a₁ s) (b s) (a s)) :
    (∫ s in (0:ℝ)..L,squareForm 0 (k s) (w s) (j s) (z s) (z₁ s) (z₂ s) + m*((z s)^2+(z₁ s)^2)) ≤
    ∫ s in (0:ℝ)..L,(z s)^2 := by
  let F := fun s => c s*(z s)^2+2*b s*z s*z₁ s+a s*(z₁ s)^2
  let G := fun s => c₁ s*(z s)^2+2*c s*z s*z₁ s+
    2*b₁ s*z s*z₁ s+2*b s*(z₁ s)^2+2*b s*z s*z₂ s+a₁ s*(z₁ s)^2+2*a s*z₁ s*z₂ s
  have dF (s) : HasDerivAt F (G s) s := by
    have d:=(((dc s).mul ((dz s).pow 2)).add ((((db s).const_mul 2).mul (dz s)).mul (dz₁ s))).add
      ((da s).mul ((dz₁ s).pow 2))
    apply d.congr_deriv
    dsimp [G]; ring
  have CG : Continuous G := by
    have cc:=continuous_iff_continuousAt.mpr fun s=>(dc s).continuousAt
    have cb:=continuous_iff_continuousAt.mpr fun s=>(db s).continuousAt
    have ca:=continuous_iff_continuousAt.mpr fun s=>(da s).continuousAt
    have cz:=continuous_iff_continuousAt.mpr fun s=>(dz s).continuousAt
    have cz₁:=continuous_iff_continuousAt.mpr fun s=>(dz₁ s).continuousAt
    dsimp [G]; fun_prop
  have ends : F L=F 0 := by dsimp [F];rw [pc,pb,pa,pz,pz₁]
  have zG : (∫ s in (0:ℝ)..L,G s)=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>dF s) (CG.intervalIntegrable ..),ends,sub_self]
  have cz:=continuous_iff_continuousAt.mpr fun s=>(dz s).continuousAt
  have cz₁:=continuous_iff_continuousAt.mpr fun s=>(dz₁ s).continuousAt
  have lhs : Continuous (fun s=>squareForm 0 (k s) (w s) (j s) (z s) (z₁ s) (z₂ s) +
      m*((z s)^2+(z₁ s)^2)) := by dsimp [squareForm,potential]; fun_prop
  have point (s) (hs:s∈Set.Icc 0 L) :
      squareForm 0 (k s) (w s) (j s) (z s) (z₁ s) (z₂ s) + m*((z s)^2+(z₁ s)^2) ≤ (z s)^2+G s := by
    have margin:=riccati_margin (u:=z s) (v:=z₁ s) (h₀ s hs) (h₁ s hs)
    dsimp [riccati00,riccati11,riccati01] at margin
    dsimp [squareForm,potential,G]
    linarith only [margin,sq_nonneg (z₂ s+b s*z s+a s*z₁ s)]
  have h:=intervalIntegral.integral_mono_on (μ:=volume) hL (lhs.intervalIntegrable ..)
    (((cz.pow 2).add CG).intervalIntegrable ..) point
  change _ ≤ ∫ s in (0:ℝ)..L,(z s)^2+G s at h
  rw [intervalIntegral.integral_add (f:=fun s=>(z s)^2) (g:=G) ((cz.pow 2).intervalIntegrable ..)
    (CG.intervalIntegrable ..),zG,add_zero] at h
  exact h

end MigrationGeometry.NormalJacobi
#print axioms MigrationGeometry.NormalJacobi.periodic_riccati_bound
