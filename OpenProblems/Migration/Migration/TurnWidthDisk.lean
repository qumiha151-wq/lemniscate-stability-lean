import Migration.TurnWidthBounds

noncomputable section
open Set Real
namespace MigrationGeometry.Flow.TurnCenter

theorem width_support {n x t W P S : ℝ} (np : 0<n) (t0 : 0≤t)
    (xt : x=n*t) (cap : WidthCap t (n*t^2))
    (width : n*W≤2+π*x)
    (tangent : (1-t)/2≤P)
    (height : P-W*x^2/(2*n)≤S) :
    23/20*t+1/50 ≤ (1+t^2)*S := by
  have cost : W*x^2/(2*n) ≤ t^2 + π/2*(n*t^2)*t := by
    rw [xt]
    apply (div_le_iff₀ (by positivity : 0<2*n)).mpr
    rw [xt] at width
    linarith only [mul_le_mul_of_nonneg_right width (show 0≤n*t^2 by positivity)]
  have side : 23/20*t+1/50≤S := by linarith only [cost,cap.2.2,tangent,height]
  linarith only [side,mul_nonneg (sq_nonneg t) (show 0≤S by linarith only [t0,side])]

theorem width_mobility {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F g h : E) {t : ℝ} (t0 : 0≤t) (tc : t≤23/100)
    (gF : 3/2*(1+t^2) ≤ inner ℝ g F)
    (gs : ‖g‖^2=9+t^2) (hn : ‖h‖≤t) (hg : |inner ℝ h g|≤t^2) :
    (1+t^2)^2*|inner ℝ h F| ≤ 23/20*t*‖F‖^2 := by
  have ts:=pow_le_pow_left₀ t0 tc 2
  have gn : ‖g‖≤301/100 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [ts,gs]
  have uv : 3*(1+t^2)*|inner ℝ h F|≤‖F‖^2*(301/100*t+t^2) := by
    have u := mul_le_mul gn hn (norm_nonneg _) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left (add_le_add u hg) (sq_nonneg ‖F‖),
      mul_le_mul_of_nonneg_right gF (abs_nonneg (inner ℝ h F)),reflection_bound F g h]
  have num : (1+t^2)*(301/100+t)≤3*(23/20) := by
    have p:=mul_le_mul (add_le_add_right ts 1) (add_le_add_right tc (301/100))
      (by positivity) (by norm_num)
    linarith only [p]
  linarith only [mul_le_mul_of_nonneg_left uv (show 0≤1+t^2 by positivity),
    mul_le_mul_of_nonneg_right num (show 0≤t*‖F‖^2 by positivity)]

/-- Transfers an initial rate coefficient to the physical disk at later time. -/
theorem width_disk {A : Set ℂ} {c0 c1 : ℂ} {R0 R t : ℝ} (pos : 0<R)
    (drift : ‖c1-c0‖≤(23/20*t)*(R-R0))
    (support : ∀e : ℂ, ‖e‖=1 → ∃y∈A, inner ℝ e c1 + (23/20*t+1/50)*R ≤ inner ℝ e y) :
    Metric.closedBall c0 ((23/20*t)*R0+R/100) ⊆ convexHull ℝ A := by
  apply closedBall_subset_convexHull_of_directional_margin (R:=(23/20*t)*R0+R/50) (by linarith)
  intro e he
  obtain ⟨y,hy,ey⟩ := support e he
  have h := real_inner_le_norm e (c0-c1)
  rw [inner_sub_right,he,one_mul,norm_sub_rev c0 c1] at h
  exact ⟨y,hy,by linarith⟩

end MigrationGeometry.Flow.TurnCenter
#print axioms MigrationGeometry.Flow.TurnCenter.width_mobility
#print axioms MigrationGeometry.Flow.TurnCenter.width_support
#print axioms MigrationGeometry.Flow.TurnCenter.width_disk
