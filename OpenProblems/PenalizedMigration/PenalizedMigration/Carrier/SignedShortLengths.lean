import PenalizedMigration.Carrier.SignedBudget

/-! # Fixed penalty cap and target winding allow every sufficiently short prescribed length -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Signed
open Gap Gap.Penalty Repeat Degree RestartDuhamel.Charge
variable {X : ℝ → ℂ} {F : ℝ → ℝ → ℂ} {R T a r B Γ γ δ L : ℝ} {v : ℂ} {n m : ℤ}

def Short (n : ℤ) (Γ B : ℝ) :=
  ∃ L₀ τ σ K : ℝ, 0 < L₀ ∧ 0 < τ ∧ 0 < σ ∧
    ∀ L ∈ Ioc (0:ℝ) L₀, ∃ U, length U = L ∧ energy U * L = K ∧
      Target n (L^4*τ) Γ B (L*σ) U

theorem short (p : Evolution freeSpeed T F) (d : n ≠ 0) (k : 0 ≤ B)
    (w : Window v r (B*|(n:ℝ)|) δ (F 0) (F T)) (z : 0 < δ) (g : 0 ≤ Γ) : Short n Γ B := by
  obtain ⟨a,D,τ,σ,_,b,c,f,y⟩ := budget p d k w z p.pos
  refine ⟨Real.sqrt (D/(Γ+1)),τ,σ,(n:ℝ)^2*(energy (F a)*length (F a)),by positivity,c,f,?_⟩
  intro L h
  obtain ⟨U,u,j,t⟩ := y L h.1
  refine ⟨U,u,j,t.restrict ((le_div_iff₀ (sq_pos_of_pos h.1)).mpr ?_)⟩
  have e := pow_le_pow_left₀ h.1.le h.2 2
  rw [Real.sq_sqrt (by positivity),le_div_iff₀ (by positivity)] at e
  nlinarith [sq_nonneg L]

theorem of_free (l : Winding.FreeExample (B*|(n:ℝ)|)) (d : n ≠ 0) (k : 0 ≤ B) (g : 0 ≤ Γ) :
    Short n Γ B := by
  obtain ⟨R,G,u,p,y,q,b⟩ := l
  let ε := (gap u (G 0) (G R) - B * |(n:ℝ)| * length (G 0)) / 3
  have z : 0 < ε := div_pos (sub_pos.mpr b) (by norm_num)
  apply short (v:=u) (r:=top u (G 0)+ε) p d k _ z g
  refine ⟨y,q,(trace p.smooth (right_mem_Icc.mpr p.pos.le)).continuous,
    lt_add_of_pos_right _ z,?_⟩
  unfold ε gap at *
  linarith

end Signed

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Signed.short
#print axioms MigrationGeometry.Carrier.Signed.of_free
