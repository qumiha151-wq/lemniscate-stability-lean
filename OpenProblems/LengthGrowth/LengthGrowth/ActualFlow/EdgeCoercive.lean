import LengthGrowth.ActualFlow.RowsParts
import LengthGrowth.ActualFlow.RowsScalar

/-! Green identities and a common resolvent bound for both reflected
boundary conditions. No assumption is needed at infinity. -/

noncomputable section
open scoped ComplexConjugate
namespace LengthGrowth.RotatingFront.Rows.Edge

theorem jet_parts {d e : Jet} (hd : Compatible d) (he : Compatible e) (i j : Fin 4)
    (h : boundary d i = 0 ∨ boundary e j = 0) :
    inner ℂ (d i.succ) (e j.castSucc) = -inner ℂ (d i.castSucc) (e j.succ) := by
  apply eq_neg_of_add_eq_zero_left
  rw [compatible_parts _ _ _ _ (hd i) (he j)]
  change -(conj (boundary d i) * boundary e j) = 0
  rcases h with h|h
  · rw [h,map_zero,zero_mul,neg_zero]
  · rw [h,mul_zero,neg_zero]

/-- The trace cancellations work equally for a pair of odd jets or a pair
of even jets. This transfers two derivatives between distinct functions. -/
theorem energy_cross (d e : Jet) (hd : Compatible d) (he : Compatible e)
    (h : ((boundary d 0 = 0 ∧ boundary d 2 = 0) ∧ (boundary e 0 = 0 ∧ boundary e 2 = 0)) ∨
      ((boundary d 1 = 0 ∧ boundary d 3 = 0) ∧ (boundary e 1 = 0 ∧ boundary e 3 = 0))) :
    inner ℂ (d 2) (e 2) = inner ℂ (d 0) (e 4) := by
  have a : inner ℂ (d 2) (e 2) = -inner ℂ (d 1) (e 3) :=
    jet_parts hd he 1 2 (h.elim (fun p => .inr p.2.2) (fun p => .inl p.1.1))
  have b : inner ℂ (d 1) (e 3) = -inner ℂ (d 0) (e 4) :=
    jet_parts hd he 0 3 (h.elim (fun p => .inl p.1.1) (fun p => .inr p.2.2))
  rw [a,b,neg_neg]

private theorem self_inner (x : H) : inner ℂ x x = (‖x‖ : ℂ)^2 :=
  inner_self_eq_norm_sq_to_K (𝕜:=ℂ) x

private theorem interpolate {x y z : H} {m : ℝ}
    (h : inner ℂ y y = -inner ℂ x z) (hx : ‖x‖ ≤ m) (hz : ‖z‖ ≤ m) : ‖y‖ ≤ m := by
  have hm := (norm_nonneg x).trans hx
  have he := norm_inner_le_norm (𝕜:=ℂ) x z
  rw [← norm_neg,← h,self_inner,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_norm] at he
  apply (sq_le_sq₀ (norm_nonneg _) hm).mp
  rw [sq m]
  exact he.trans (mul_le_mul hx hz (norm_nonneg _) hm)

theorem jet_energy (z : ℂ) (d : Jet) (hd : Compatible d)
    (boundary_pair : (boundary d 0 = 0 ∧ boundary d 2 = 0) ∨
      (boundary d 1 = 0 ∧ boundary d 3 = 0)) :
    inner ℂ (d 0) (z • d 0 - (-d 4 - (5/2:ℂ) • d 2 - (2:ℂ) • d 0)) =
      (z+7/16) * (‖d 0‖ : ℂ)^2 + (‖d 2 + (5/4 : ℂ) • d 0‖ : ℂ)^2 := by
  have a : inner ℂ (d 1) (d 1) = -inner ℂ (d 0) (d 2) :=
    jet_parts hd hd 0 1 (boundary_pair.imp And.left And.left)
  have b : inner ℂ (d 2) (d 0) = -inner ℂ (d 1) (d 1) :=
    jet_parts hd hd 1 0 (boundary_pair.symm.imp And.left And.left)
  rw [a,neg_neg] at b
  have e := energy_cross d d hd hd (boundary_pair.imp (fun p => ⟨p,p⟩) (fun p => ⟨p,p⟩))
  rw [← self_inner (d 0),← self_inner (d 2 + (5/4:ℂ) • d 0)]
  simp only [inner_sub_right,inner_neg_right,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,b,e,map_div₀,map_ofNat]
  ring

/-- Coercivity for either endpoint convention, in the maximum norm on jets. -/
theorem jet_coercive {z : ℂ} (hz : -(1/4) ≤ z.re) (d : Jet) (hd : Compatible d)
    (boundary_pair : (boundary d 0 = 0 ∧ boundary d 2 = 0) ∨
      (boundary d 1 = 0 ∧ boundary d 3 = 0)) :
    ‖d‖ ≤ 60 * ‖z • d 0 - (-d 4 - (5/2:ℂ) • d 2 - (2:ℂ) • d 0)‖ := by
  let f := z • d 0 - (-d 4 - (5/2:ℂ) • d 2 - (2:ℂ) • d 0)
  have nn := norm_nonneg f
  have k := norm_inner_le_norm (𝕜:=ℂ) (d 0) f
  have en : inner ℂ (d 0) f =
      (z+7/16) * (‖d 0‖ : ℂ)^2 + (‖d 2 + (5/4 : ℂ) • d 0‖ : ℂ)^2 :=
    jet_energy z d hd boundary_pair
  rw [en] at k
  obtain ⟨_,ex,ez,ey⟩ := energy_scalar hz (norm_nonneg _) (norm_nonneg _) nn k
  have h₀ : ‖d 0‖ ≤ 60*‖f‖ := by linarith only [nn,ex]
  have h₂ : ‖d 2‖ ≤ 11*‖f‖ := by
    have h := norm_sub_le (d 2 + (5/4:ℂ) • d 0) ((5/4:ℂ) • d 0)
    rw [add_sub_cancel_right,norm_smul,show ‖(5/4:ℂ)‖ = 5/4 by simp] at h
    have y := (le_mul_of_one_le_left (norm_nonneg _) (scale_ge z)).trans ey
    linarith only [nn,h,y,ex]
  have h₄ : ‖d 4‖ ≤ 60*‖f‖ := by
    have eq : d 4 = f - z • d 0 - (5/2:ℂ) • d 2 - (2:ℂ) • d 0 := by unfold f; abel
    have bound : ‖d 4‖ ≤ ‖f‖ + ‖z • d 0‖ + ‖(5/2:ℂ) • d 2‖ + ‖(2:ℂ) • d 0‖ := by
      rw [eq]
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    rw [norm_smul,norm_smul,norm_smul,show ‖(5/2:ℂ)‖ = 5/2 by simp,
      show ‖(2:ℂ)‖ = 2 by simp] at bound
    linarith only [bound,ez,ex,h₂,nn]
  have h₂' : ‖d 2‖ ≤ 60*‖f‖ := by linarith only [h₂,nn]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · exact h₀
  · exact interpolate (jet_parts hd hd 0 1 (boundary_pair.imp And.left And.left)) h₀ h₂'
  · exact h₂'
  · exact interpolate (jet_parts hd hd 2 3 (boundary_pair.imp And.right And.right)) h₂' h₄
  · exact h₄

end LengthGrowth.RotatingFront.Rows.Edge
#print axioms LengthGrowth.RotatingFront.Rows.Edge.energy_cross
#print axioms LengthGrowth.RotatingFront.Rows.Edge.jet_coercive
