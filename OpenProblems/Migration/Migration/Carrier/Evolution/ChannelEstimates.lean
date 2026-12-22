import Migration.Carrier.Evolution.OrderNorm

/-! # Time derivative control and four derivatives of gain including an inactive zero mode -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d a b σ ν t s : ℝ} {c : ℝ × ℝ → ℝ} {n : ℤ}
  {f : ℝ → ℂ} {k : ℕ} {M : ℤ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [CompleteSpace E] {x : ℤ → E} {δ : ℝ}
namespace Rate
variable {h : Rate c A B d} {g : Clock A B a b σ} (S : Scale a b E)
  {ν : ℝ}

theorem Bounds.velocity (bnd : Bounds h g ν k M) (s : OrderSum wt k x) :
    OrderSum wt k (h.velocity g S ν x) ∧
    orderNorm wt k (h.velocity g S ν x) ≤
      (1 + d⁻¹ * mom M k) * orderNorm wt k x := by
  obtain ⟨p,l⟩ := bnd.drag S s
  obtain ⟨t,u⟩ := order_sub (fun i => (wt_pos i).le) s p
  rw [add_mul,one_mul]
  exact ⟨t,u.trans (add_le_add le_rfl l)⟩

theorem solve_null (h : Rate c A B d) (g : Clock A B a b σ) (ν : ℝ) :
    h.solve g ν 0 = 0 ∧ h.product g ν 0 = 0 := by
  constructor <;> ext <;> simp [solve,product,combine]

omit [CompleteSpace E] in
theorem channel_null (h : Rate c A B d) (g : Clock A B a b σ) (ν : ℝ) :
    h.path g S ν 0 = 0 ∧ h.value g S ν 0 = 0 ∧ h.velocity g S ν 0 = 0 := by
  have l : S.into ∘ (0 : ℤ → E) = 0 := funext fun _ => map_zero S.into
  obtain ⟨j,w⟩ := h.solve_null g ν
  have e : h.path g S ν 0 = 0 := by rw [path,l,j]
  refine ⟨e,?_,?_⟩
  · rw [value,e]
    exact funext fun _ => map_zero _
  exact funext fun n => by simp only [velocity,drag,l,w,Pi.zero_apply,map_zero,smul_zero,
    sub_zero]

theorem Bounds.active (bnd : Bounds h g ν k M)
    (p : 0 < δ) (v : δ ≤ |ν| ∨ x = 0) (s : OrderSum wt k x) :
    OrderSum wt k (h.value g S ν x) ∧
    eig ν ^ 4 * orderNorm wt k (h.value g S ν x) ≤
      cost4 d δ * mom M k * orderNorm wt k x := by
  rcases v with r | r
  · exact bnd.fourth S p r s
  rw [r,(h.channel_null S g ν).2.1,(order_zero wt k).2,mul_zero,mul_zero]
  exact ⟨(order_zero wt k).1,le_rfl⟩

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.Bounds.velocity
#print axioms MigrationGeometry.Carrier.Evolution.Rate.channel_null
#print axioms MigrationGeometry.Carrier.Evolution.Rate.Bounds.active
