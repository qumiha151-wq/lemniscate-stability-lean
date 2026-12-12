import Migration.TurnCenterBounds

noncomputable section
open Set
namespace MigrationGeometry.Flow.TurnCenter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The same reflection controls both the mean of the force and
its projection onto a signed observable. -/
theorem reflection_bound (F g h : E) :
    2*inner ℝ g F*|inner ℝ h F| ≤
    ‖F‖^2*(‖g‖*‖h‖+|inner ℝ h g|) := by
  let V := (2*inner ℝ g F) • F - ‖F‖^2 • g
  have eq : ‖V‖ = ‖F‖^2*‖g‖ := by
    suffices s : ‖V‖^2 = (‖F‖^2*‖g‖)^2 from
      le_antisymm (le_of_sq_le_sq s.le (by positivity)) (le_of_sq_le_sq s.ge (norm_nonneg _))
    dsimp only [V]
    rw [←real_inner_self_eq_norm_sq]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_comm F g]
    simp only [real_inner_self_eq_norm_sq]
    ring
  have c:=abs_real_inner_le_norm h V
  rw [eq] at c
  have e : (2*inner ℝ g F)*inner ℝ h F=inner ℝ h V+‖F‖^2*inner ℝ h g := by
    dsimp only [V]
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
    ring
  calc
    _ ≤ |(2*inner ℝ g F)*inner ℝ h F| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    _ ≤ _ := by
      rw [e]
      have tri:=abs_add_le (inner ℝ h V) (‖F‖^2*inner ℝ h g)
      rw [abs_mul,abs_of_nonneg (sq_nonneg ‖F‖)] at tri
      linarith only [c,tri]

theorem projected_mobility (F g h : E) {x : ℝ}
    (xp : 0≤x) (xc : x≤14/25)
    (gF : 3/2+6*x^2 ≤ inner ℝ g F)
    (gn : ‖g‖≤153/50) (hn : ‖h‖≤x) (hg : |inner ℝ h g|≤x^2) :
    (1+x^2)^2*|inner ℝ h F| ≤ 13/25*‖F‖^2 := by
  have uv : (3+12*x^2)*|inner ℝ h F|≤‖F‖^2*(153/50*x+x^2) := by
    have u := mul_le_mul gn hn (norm_nonneg _) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left (add_le_add u hg) (sq_nonneg ‖F‖),
      mul_le_mul_of_nonneg_right gF (abs_nonneg (inner ℝ h F)),reflection_bound F g h]
  apply le_of_mul_le_mul_left (a:=3+12*x^2) _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left uv (sq_nonneg (1+x^2)),
    mul_le_mul_of_nonneg_right (mobility_bound xp xc) (sq_nonneg ‖F‖)]

/-- The later convex hull contains a disk about the earlier curvature center. -/
theorem turn_center_disk {A : Set ℂ} {c0 c1 : ℂ} {R0 R : ℝ} (pos : 0<R)
    (drift : ‖c1-c0‖≤(13/25)*(R-R0))
    (support : ∀e : ℂ, ‖e‖=1 → ∃y∈A, inner ℝ e c1 + (27/50)*R ≤ inner ℝ e y) :
    Metric.closedBall c0 ((13/25)*R0+R/100) ⊆ convexHull ℝ A := by
  apply closedBall_subset_convexHull_of_directional_margin (R:=(13/25)*R0+R/50) (by linarith)
  intro e he
  obtain ⟨y,hy,ey⟩ := support e he
  have h := real_inner_le_norm e (c0-c1)
  rw [inner_sub_right,he,one_mul,norm_sub_rev c0 c1] at h
  exact ⟨y,hy,by linarith⟩

end MigrationGeometry.Flow.TurnCenter
#print axioms MigrationGeometry.Flow.TurnCenter.projected_mobility
#print axioms MigrationGeometry.Flow.TurnCenter.turn_center_disk
