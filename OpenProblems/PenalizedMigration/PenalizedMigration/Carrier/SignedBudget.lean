import PenalizedMigration.Carrier.JointOrientation

/-! # A dimensionless penalty bound at any prescribed winding, including the exact scale-invariant energy -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Signed
open Gap Gap.Penalty Repeat Degree RestartDuhamel.Charge
variable {X : ℝ → ℂ} {F : ℝ → ℝ → ℂ} {R T a r B Γ γ δ L : ℝ} {v : ℂ} {n m : ℤ}

theorem budget (p : Evolution freeSpeed T F) (d : n ≠ 0) (k : 0 ≤ B)
    (w : Window v r (B*|(n:ℝ)|) δ (F 0) (F T)) (z : 0 < δ)
    {ε : ℝ} (e : 0 < ε) :
    ∃ a D τ σ, Restart F T v r (B*|(n:ℝ)|) δ ε a ∧ 0 < D ∧ 0 < τ ∧ 0 < σ ∧
      ∀ L : ℝ, 0 < L → ∃ U : ℝ → ℂ,
        length U = L ∧ energy U * L = (n:ℝ)^2 * (energy (F a) * length (F a)) ∧
        Target n (L^4*τ) (D/L^2) B (L*σ) U := by
  obtain ⟨a,D,τ,σ,l,b,c,f,y⟩ := Winding.length_range p w z e
  let u := |(n:ℝ)|
  have h : 0 < u := abs_pos.mpr (by exact_mod_cast d)
  refine ⟨a,D*u^2,τ/u^4,σ/u,l,by positivity,by positivity,by positivity,?_⟩
  intro L o
  obtain ⟨X,m,j,g⟩ := y _ (div_pos o h)
  obtain ⟨U,q,s,t⟩ := transfer g d k
  refine ⟨U,?_,?_,?_⟩
  · rw [q,m,mul_div_cancel₀ _ h.ne']
  · have v : (n:ℝ)^2 = u^2 := (sq_abs _).symm
    rw [s,v,← j]
    change u*energy X*L = u^2*(energy X*(L/u))
    field_simp
  · rw [show L^4*(τ/u^4) = (L/u)^4*τ by rw [div_pow]; ring,
      show D*u^2/L^2 = D/(L/u)^2 by rw [div_pow,div_div_eq_mul_div],
      show L*(σ/u) = L/u*σ by ring]
    exact t

end Signed

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Signed.budget
