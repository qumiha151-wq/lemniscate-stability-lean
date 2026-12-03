import Migration.RiccatiTubeLoss

noncomputable section
namespace MigrationGeometry.NormalJacobi

/-- The two diagonal entries are the only entries changed when the scalar
curvature and its first two derivatives change. The witness is kept fixed. -/
theorem transfer_diagonal_margin
    {k w j K W J V B H α β γ c₁ b a₁ a e m loss : ℝ}
    (vk : |k|≤V) (vw : |w|≤B) (vj : |j|≤H)
    (dk : |K-k|≤α) (dw : |W-w|≤β) (dj : |J-j|≤γ)
    (pos₀ : m+|e|≤riccati00 k w j c₁ b) (pos₁ : m+|e|≤riccati11 k a₁ b a)
    (cost₀ : 3*(2*B+β)*β+(7/2)*(V*γ+(H+γ)*α)+5*(V+α)^3*α ≤ loss)
    (cost₁ : (5/2)*(2*V+α)*α≤loss) :
    (m-loss)+|e|≤riccati00 K W J c₁ b ∧
    (m-loss)+|e|≤riccati11 K a₁ b a := by
  have x : -(W^2-w^2) ≤ (2*B+β)*β := (neg_le_abs _).trans (square_difference vw dw)
  have y : -(K*J-k*j) ≤ V*γ+(H+γ)*α := (neg_le_abs _).trans (product_difference vk vj dk dj)
  have z : -(K^4-k^4) ≤ 4*(V+α)^3*α := (neg_le_abs _).trans (fourth_difference vk dk)
  have h:= (le_abs_self _).trans (square_difference vk dk)
  unfold riccati00 at pos₀ ⊢
  unfold riccati11 at pos₁ ⊢
  constructor <;> linarith only [x,y,z,h,pos₀,pos₁,cost₀,cost₁]

end MigrationGeometry.NormalJacobi
#print axioms MigrationGeometry.NormalJacobi.transfer_diagonal_margin
