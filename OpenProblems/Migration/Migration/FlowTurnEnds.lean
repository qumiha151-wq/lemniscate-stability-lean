import Migration.FlowTurnShift

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Turn
namespace Code
variable (u : Code)
def left := u.h-u.v*(Real.pi/2)
def right := u.h+u.v*(Real.pi/2)

theorem traces : 0 ≤ u.left ∧ 0 ≤ u.right ∧ 0 < u.left+u.right ∧
    u.right-u.left = u.v*Real.pi := by
  have h := u.bound
  have a : |u.v*(Real.pi/2)| ≤ u.h := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < Real.pi/2)]
    exact h
  unfold left right
  rcases abs_le.mp a with ⟨x,y⟩
  exact ⟨by linarith,by linarith,by linarith [u.positive],by ring⟩

theorem distinguish (w : Code) : u = w ↔ u.left = w.left ∧ u.right = w.right := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  rintro ⟨h,k⟩
  have d : u.v = w.v := by
    apply mul_right_cancel₀ Real.pi_pos.ne'
    rw [← u.traces.2.2.2,← w.traces.2.2.2,h,k]
  unfold left at h
  rw [d] at h
  have v : u.h = w.h := by linarith only [h]
  cases u
  cases w
  simp only at d v
  subst_vars
  rfl

def join (x y : ℝ) (a : 0 ≤ x) (b : 0 ≤ y) (c : 0 < x+y) : Code where
  h := (x+y)/2
  v := (y-x)/Real.pi
  positive := half_pos c
  bound := by
    rw [abs_div,abs_of_pos Real.pi_pos,div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos]
    have h : |y-x| ≤ x+y := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith only [mul_le_mul_of_nonneg_right h Real.pi_pos.le]

theorem ends (x y : ℝ) (a : 0 ≤ x) (b : 0 ≤ y) (c : 0 < x+y) :
    (join x y a b c).left = x ∧ (join x y a b c).right = y := by
  have p := Real.pi_pos
  simp only [left,right,join]
  constructor <;> field_simp <;> ring
end Code

namespace Profile
variable (p : Profile)
theorem limits : Tendsto p.h atBot (𝓝 p.code.left) ∧
    Tendsto p.h atTop (𝓝 p.code.right) := by
  let g := StrictMono.orderIsoOfSurjective _ p.increasing p.covers
  have a : Tendsto p.z atBot atBot := g.tendsto_atBot
  have b : Tendsto p.z atTop atTop := g.tendsto_atTop
  have x := ((tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atBot).1).comp a
  have y := ((tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1).comp b
  rw [show p.h = _ from funext p.affine]
  constructor
  · change Tendsto _ _ (𝓝 (p.offset 0-p.v*(Real.pi/2)))
    rw [sub_eq_add_neg,← mul_neg]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul x)
  · exact tendsto_const_nhds.add (tendsto_const_nhds.mul y)

theorem coding (q : Profile) :
    Equivalent p q ↔ p.code.left = q.code.left ∧ p.code.right = q.code.right := by
  rw [equivalent_iff, Code.distinguish]
end Profile

theorem construct (x y : ℝ) (a : 0 ≤ x) (b : 0 ≤ y) (c : 0 < x+y) :
    ∃ p : Profile, Tendsto p.h atBot (𝓝 x) ∧ Tendsto p.h atTop (𝓝 y) ∧
    p.v = (y-x)/Real.pi ∧ (∀ t, Graph.Phase t p.Y) ∧
    ∀ q : Profile, Tendsto q.h atBot (𝓝 x) → Tendsto q.h atTop (𝓝 y) → Equivalent p q := by
  let u := Code.join x y a b c
  have e : u.build.code.left = x ∧ u.build.code.right = y := by
    rw [u.realized]
    exact Code.ends x y a b c
  have h := u.build.limits
  rw [e.1,e.2] at h
  refine ⟨u.build,h.1,h.2,rfl,u.build.solution,fun q s t => ?_⟩
  rw [Profile.coding,e.1,e.2]
  exact ⟨tendsto_nhds_unique s q.limits.1,tendsto_nhds_unique t q.limits.2⟩

end Turn

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Turn.Profile.limits
#print axioms MigrationGeometry.Chart.Turn.Profile.coding
#print axioms MigrationGeometry.Chart.Turn.construct
