import Migration.Carrier.Terminal.SpatialProfile

/-! # The spatial expansion at the terminal slice of the exact normal motion -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Terminal

section
open Frequency Evolution LongPeriod CellFourier Wiener Reconstruction
variable {a b t C L J K M F G : ℝ} {N : ℤ} {j i m : ℕ} {τ : Icc a b}
  {f g : Wiener.Field a b} {p : ℤ → Paths a b}
open Modulation Orbit Release Departure
variable {A B E R : ℝ} {Y : ℝ → ℝ → ℂ} {W : Background Y A B}
  (S : Solver W N a b j C L J) {P : Pair a b} (k : Bool)
  (c : 0 ≤ C) (l : 0 ≤ L) (h : Strong N j P M)
variable (D : Branch) {r d η : ℝ} {X₀ X H U : ℝ → ℝ → ℂ}

structure Detailed (Y : ℝ → ℝ → ℂ) (N : ℤ) (a b : ℝ) (j : ℕ)
    (X₀ X H U : ℝ → ℝ → ℂ) (F G : ℝ) : Prop extends Twin Y N a b X₀ X H U F where
  position : ∀ t ∈ Icc a b, Spatial j (X t - (pose Y N t + H t + U t)) (G*(N:ℝ)⁻¹)
  slowly : ∀ t ∈ Icc a b, Spatial j (deriv (U t)) (G*(N:ℝ)⁻¹)
  regularU : ∀ t, Differentiable ℝ (U t)
  periodU : ∀ t, Function.Periodic (U t) ((N:ℝ)*(2*π))
  periodX : ∀ t, Function.Periodic (X t) ((N:ℝ)*(2*π))

theorem precise_solution (W : Background Y A B) (j : ℕ) :
    ∃ F G η : ℝ, 0 < F ∧ 0 ≤ G ∧ 0 < η ∧ ∀ᶠ N : ℤ in atTop, 0 < N ∧
      ∀ {a b}, PhaseLinear.Dilation A B a b (TwoModes.rate N) → b ≤ 0 →
      ∀ {r}, r^2 ≤ η → Range A B a b N W.δ r ∧
      ∃ X₀ X U, Detailed Y N a b j X₀ X (release D Y (N:ℝ)⁻¹ r) U F G := by
  obtain ⟨C,L,J,M,η,c,l,e,m,v,g⟩ := solve_release D W j
  obtain ⟨E,w,t⟩ := uniform_bounds W j c l
  obtain ⟨K,d⟩ := sizes W
  obtain ⟨B₀,s,h⟩ := uniform_position W j
  have q : 0 < trackingCost A B K C L J E M := by
    have o : 0 < K+E*M := add_pos_of_pos_of_nonneg d.pos
      (mul_nonneg (zero_le_one.trans w) m)
    exact o.trans_le ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  let G := max (fullCost B₀ C L M) (2*Orbit.price C L*M)
  have u : 0 ≤ G := (fullCost_nn s c l m).trans (le_max_left _ _)
  refine ⟨_,_,η,q,u,v,?_⟩
  filter_upwards [g] with N z
  refine ⟨z.1,?_⟩
  intro a b y o r p
  obtain ⟨i,S,P,l₀,_,f,b₀⟩ := z.2 y o p
  let H := release D Y (N:ℝ)⁻¹ r
  have j₀ : Motion N a b H := trace_motion (height_pattern D W.control.base W.cycle W.δ) i
  have n := S.positive
  have w₀ : 0 ≤ (N:ℝ)⁻¹ := by positivity
  refine ⟨i,curve S 0 (P false),curve S H (P true),(solution S (P false)).U,
    ⟨physical_solution S false (no_motion N a b) (perturb_zero H) f b₀,
      physical_solution S true j₀ (perturb_true H) f b₀,
      tracking S c l d (t S) l₀ e m (no_motion N a b) false,
      tracking S c l d (t S) l₀ e m j₀ true⟩,?_,?_,?_,?_,?_⟩
  · exact fun s a => (spatial_profile S c l l₀ (h S) H ⟨s,a⟩).enlarge
      (mul_le_mul_of_nonneg_right (le_max_left _ _) w₀)
  · intro s a
    have b := translation_order S false c l l₀ ⟨s,a⟩
    rw [← mul_assoc] at b
    exact b.enlarge (mul_le_mul_of_nonneg_right (le_max_right _ _) w₀)
  · exact fun s => ((solution S (P false)).six s).differentiable (by decide)
  · exact horizontal_period _ n 0
  · intro s
    have a : Function.Periodic (H s) ((N:ℝ)*(2*π)) :=
      trace_period (height_pattern D W.control.base W.cycle W.δ) i
    exact ((track_period n W.cycle s).add a).add (shift_period S _ s)

end

/-! ## Identifying the centered terminal cell without changing the translation -/

section
open Modulation Orbit Release Departure Reconstruction
variable {Y : ℝ → ℝ → ℂ} {A B a b F G η r t d : ℝ} {N : ℤ} {j : ℕ}
  {W : Background Y A B} (D : Branch)
variable {X₀ X H U : ℝ → ℝ → ℂ}

def periodicPart (Z : ℝ → ℂ) (x : ℝ) :=
  Z x - (drift:ℂ)*(x:ℂ) - Modulation.offset

def placement (Y : ℝ → ℝ → ℂ) (N : ℤ) (Z U : ℝ → ℂ) (x : ℝ) :=
  (((N:ℝ)*drift:ℝ):ℂ) * Y 0 (x/(N:ℝ)) +
    da Y 0 (x/(N:ℝ)) * periodicPart Z x + U x

theorem part_eq (r x : ℝ) :
    periodicPart (D.trajectory r 0) x =
      Modulation.P x + Carrier.N x * (D.displacement r 0 x:ℂ) := by
  simp only [periodicPart,Branch.trajectory,history,Departure.cell,Pi.add_apply,
    Modulation.Vertical.moving,Modulation.Vertical.dressed,one_mul,
    Modulation.P,Modulation.residual,Branch.displacement]
  abel

theorem placement_eq (d : RegularOn Y (Icc A B)) (s : |r| ≤ 1/4)
    (v : (0:ℝ) ∈ Icc A B) (N : ℤ) (u : ℝ → ℂ) :
    placement Y N (D.trajectory r 0) u =
      pose Y N 0 + release D Y (N:ℝ)⁻¹ r 0 + u := by
  funext x
  have k : slowTime (N:ℝ)⁻¹ 0 ∈ Icc A B := by simpa [slowTime] using v
  simp only [placement,part_eq,Pi.add_apply,pose,Orbit.center,scaleAt,
    release_value D d s le_rfl k x,mul_zero,slowTime,div_eq_inv_mul]
  ring

variable {D : Branch} {W₀ : Background Y A 0}
  (g : Range A 0 a 0 N W₀.δ r)
  (e : Detailed Y N a 0 j X₀ X (release D Y (N:ℝ)⁻¹ r) U F G)
include g e

theorem endpoint_profile :
    Spatial j (X 0 - placement Y N (D.trajectory r 0) (U 0)) (G*(N:ℝ)⁻¹) := by
  rw [placement_eq D W₀.control.base g.small (right_mem_Icc.mpr W₀.lt.le)]
  exact e.position _ (right_mem_Icc.mpr g.clock.le)

theorem endpoint_translation :
    (∀ x, ‖U 0 x‖ ≤ F) ∧ Spatial j (deriv (U 0)) (G*(N:ℝ)⁻¹) :=
  ⟨e.fast.size 0 (right_mem_Icc.mpr g.clock.le),e.slowly 0 (right_mem_Icc.mpr g.clock.le)⟩

end

end Terminal

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Terminal.precise_solution
#print axioms MigrationGeometry.Carrier.Terminal.part_eq
#print axioms MigrationGeometry.Carrier.Terminal.placement_eq
#print axioms MigrationGeometry.Carrier.Terminal.endpoint_profile
#print axioms MigrationGeometry.Carrier.Terminal.endpoint_translation
