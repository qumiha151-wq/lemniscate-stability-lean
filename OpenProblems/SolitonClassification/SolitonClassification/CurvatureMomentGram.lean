import SolitonClassification.AffineForceEquality

noncomputable section
open Set MeasureTheory
namespace ClosedSimilarity.PeriodicSupportProfile
variable {a b L : ℝ} (u : PeriodicSupportProfile a b L)

theorem integral_affine_square (A B C : ℝ) :
    (∫s in 0..L,(A+B*u.k s+C*u.force s)^2) =
      L*A^2+2*A*B*u.totalSignedCurvature+A*C*u.cubicMoment+
      B^2*u.bending+2*B*C*(a*L)+C^2*(a*u.bending/2) := by
  have ck:=u.continuous_k
  have cf:=u.continuous_force
  calc
    _ = ∫s in 0..L,A^2+(2*A*B)*u.k s+(2*A*C)*u.force s+B^2*(u.k s)^2+
        (2*B*C)*(u.k s*u.force s)+C^2*(u.force s)^2 := by
      apply intervalIntegral.integral_congr
      intro s _
      ring
    _ = _ := by
      have eK : (∫s in 0..L,u.k s)=u.totalSignedCurvature := rfl
      have eE : (∫s in 0..L,u.k s^2)=u.bending := rfl
      have eF : (∫s in 0..L,u.force s^2)=a*u.bending/2 := u.forceSquare_eq
      simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
        [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
         sub_zero,smul_eq_mul,eK,eE,eF,u.integral_force,u.integral_k_force]
      ring

def momentDeterminant := (L*u.bending-u.totalSignedCurvature^2)*
    (2*a*L*u.bending-u.cubicMoment^2) - (2*a*L^2-u.totalSignedCurvature*u.cubicMoment)^2

/-- Strict determinant inequality, valid for all angular rates and periods. -/
theorem momentDeterminant_pos (hL : 0<L) (non : ¬∃c,∀s,u.k s=c) : 0<u.momentDeterminant := by
  let K:=u.totalSignedCurvature
  let E:=u.bending
  let W:=u.cubicMoment/2
  let V:=L*E-K^2
  let D:=a*L^2-K*W
  let Z:=a*L*E/2-W^2
  have vtest := u.affine_residual_positive hL non (-K) L 0 (Or.inr (Or.inl hL.ne'))
  rw [u.integral_affine_square] at vtest
  have eqv : L*(-K)^2+2*(-K)*L*u.totalSignedCurvature+(-K)*0*u.cubicMoment+
      L^2*u.bending+2*L*0*(a*L)+0^2*(a*u.bending/2) = L*V := by dsimp [K,V,E];ring
  rw [eqv] at vtest
  have vpos : 0<V := (mul_pos_iff_of_pos_left hL).mp vtest
  have test := u.affine_residual_positive hL non (D*K-V*W) (-D*L) (V*L)
    (Or.inr (Or.inr (mul_pos vpos hL).ne'))
  rw [u.integral_affine_square] at test
  have eqn : L*(D*K-V*W)^2+2*(D*K-V*W)*(-D*L)*u.totalSignedCurvature+
      (D*K-V*W)*(V*L)*u.cubicMoment+(-D*L)^2*u.bending+2*(-D*L)*(V*L)*(a*L)+
      (V*L)^2*(a*u.bending/2)=(L*V)*(V*Z-D^2) := by dsimp [K,V,E,W,D,Z];ring
  rw [eqn] at test
  have main := (mul_pos_iff_of_pos_left (mul_pos hL vpos)).mp test
  have final : u.momentDeterminant=4*(V*Z-D^2) := by
    dsimp [momentDeterminant,K,V,E,W,D,Z]
    ring
  rw [final]
  positivity

theorem momentDeterminant_zero_iff_circle (hL : 0<L) : u.momentDeterminant=0 ↔
    ∃c,c≠0 ∧ c^4=2*a ∧ (∀s,u.k s=c) ∧ (∀s,u.v s=0) ∧
      (∀s,u.p s= -1/c) ∧ (∀s,u.q s=0) := by
  constructor
  · intro zero
    have con : ∃c,∀s,u.k s=c := by
      by_contra non
      exact (u.momentDeterminant_pos hL non).ne' zero
    obtain ⟨c,curv⟩:=con
    apply u.one_sign_centered_circle_of_period hL
    rcases le_total 0 c with h|h
    · exact Or.inl (fun s=>(curv s).symm ▸ h)
    · exact Or.inr (fun s=>(curv s).symm ▸ h)
  · rintro ⟨c,_,fourth,curv,_,_,_⟩
    simp only [momentDeterminant,bending,totalSignedCurvature,cubicMoment,curv,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    have h : 2*a*L^2-(L*c)*(L*c^3)=0 := by linear_combination -L^2*fourth
    rw [h]
    ring

#print axioms momentDeterminant_pos
#print axioms momentDeterminant_zero_iff_circle
end ClosedSimilarity.PeriodicSupportProfile
