import Migration.ContinuationGlobal

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


/-- A whole open ball of data uses one interval and one fixed point map. -/
structure LaunchStep (D : ℝ) where
  h : ℝ
  pos : 0<h
  size : 0≤D
  room : (D+1)+(h+Real.sqrt h)*((7*(D+2)^3+(D+2)^5)/2)<D+2
  small : (h+Real.sqrt h)*((21*(D+2)^2+5*(D+2)^4)/2)<1

theorem launch_available {D : ℝ} (hd : 0≤D) : Nonempty (LaunchStep D) := by
  let R := D+2
  have hr : 0≤R := by unfold R; positivity
  let M := (7*R^3+R^5)/2
  let K := (21*R^2+5*R^4)/2
  have hm : 0≤M := by unfold M; positivity
  have hk : 0≤K := by unfold K; positivity
  let C := 1+M+K
  have hC : 1≤C := by unfold C; linarith
  have cp := zero_lt_one.trans_le hC
  let s := 1/(4*C)
  have hs : 0<s := by unfold s; positivity
  have eq : s*(4*C) = 1 := by unfold s; field_simp [cp.ne']
  have hs1 : s ≤ 1 := by nlinarith only [eq, mul_nonneg hs.le (sub_nonneg.mpr hC)]
  have bd {x : ℝ} (hx : x ≤ C) : (s^2+Real.sqrt (s^2))*x < 1 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx (by positivity))
    rw [Real.sqrt_sq hs.le]
    have a : s^2+s ≤ 2*s := by nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
    linarith only [eq,mul_le_mul_of_nonneg_right a cp.le]
  refine ⟨⟨s^2,sq_pos_of_pos hs,hd,?_,bd (show K ≤ C by unfold C;linarith)⟩⟩
  change D+1+(s^2+Real.sqrt (s^2))*M<D+2
  linarith only [bd (show M ≤ C by unfold C;linarith)]

namespace LaunchStep

variable {D : ℝ} (S : LaunchStep D)

include S in
theorem ball : 0 ≤ D+2 := by have := S.size; linarith

theorem exists_sol (d : Data) (b : ‖d‖<D+1) :
    ∃! x : Spectrum S.h, ‖x‖≤D+2 ∧ picard S.pos d x=x :=
  local_unique S.pos S.ball d ((add_lt_add_left b _).trans S.room).le S.small

open Classical in
def solve (d : Data) : Spectrum S.h :=
  if b : ‖d‖<D+1 then (S.exists_sol d b).exists.choose else 0

theorem solve_spec {d : Data} (b : ‖d‖<D+1) :
    ‖S.solve d‖≤D+2 ∧ picard S.pos d (S.solve d)=S.solve d := by
  rw [solve,dif_pos b]
  exact (S.exists_sol d b).exists.choose_spec

theorem solve_strict {d : Data} (b : ‖d‖<D+1) :
    ‖S.solve d‖<D+2 := by
  obtain ⟨bx,fx⟩ := S.solve_spec b
  apply lt_of_le_of_lt _ S.room
  nth_rw 1 [←fx]
  unfold picard
  apply (norm_add_le ..).trans
  exact add_le_add ((heat_norm ..).trans b.le)
    ((lift_bound ..).trans (mul_le_mul_of_nonneg_left
      ((rhs_bounds S.ball).1 _ bx) (by have := S.pos; positivity)))

theorem solve_unique {d : Data} (b : ‖d‖<D+1) {x : Spectrum S.h}
    (bx : ‖x‖≤D+2) (fx : picard S.pos d x=x) : x=S.solve d :=
  (S.exists_sol d b).unique ⟨bx,fx⟩ (S.solve_spec b)

theorem solve_cont {d : Data} (b : ‖d‖<D+1) : ContinuousAt S.solve d := by
  have ev : ∀ᶠ a : Data in 𝓝 d, ‖a‖<D+1 := continuous_norm.continuousAt.eventually (gt_mem_nhds b)
  let K := (S.h+Real.sqrt S.h)*((21*(D+2)^2+5*(D+2)^4)/2)
  have kp : 0 < 1-K := sub_pos.mpr S.small
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ,hd,ne⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨min δ (ε*(1-K)),lt_min hd (mul_pos hε kp),?_⟩
  intro a ha
  obtain ⟨bx,fx⟩ := S.solve_spec (ne (lt_min_iff.mp ha).1)
  obtain ⟨by',fy⟩ := S.solve_spec b
  rw [dist_eq_norm]
  refine (dependence S.pos S.ball a d bx by' fx fy S.small).trans_lt ((div_lt_iff₀ kp).mpr ?_)
  rw [←dist_eq_norm]
  exact (lt_min_iff.mp ha).2

end LaunchStep

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.launch_available
#print axioms MigrationGeometry.RestartDuhamel.LaunchStep.solve_cont
#print axioms MigrationGeometry.RestartDuhamel.LaunchStep.solve_unique
