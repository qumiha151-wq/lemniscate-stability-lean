import Migration.Carrier.Comparison.FourierTrace

/-! # Retaining the complete terminal Fourier estimates for the same resolved motion -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Comparison

section
open Terminal Frequency Evolution LongPeriod CellFourier Wiener Reconstruction
variable {a b t C L J K M F G : ℝ} {N : ℤ} {j i m : ℕ} {τ : Icc a b}
  {f g : Wiener.Field a b} {p : ℤ → Paths a b}
open Modulation Orbit Release Departure
variable {A B E R : ℝ} {Y : ℝ → ℝ → ℂ} {W : Background Y A B}
  (S : Solver W N a b (j+1) C L J) {P : Pair a b} (k : Bool)
  (c : 0 ≤ C) (l : 0 ≤ L) (h : Strong N (j+1) P (M*(N:ℝ)⁻¹))
variable (z : Coefficients Y N a b (j+1) K)
variable (V : ℝ → ℝ → ℂ)


include c l h
theorem static_translation (τ : Icc a b) :
    Static N j (deriv ((solution S (P k)).U τ)) ((2*Orbit.price C L*M)*(N:ℝ)⁻¹) := by
  rw [slope_eq,mul_assoc (2*Orbit.price C L)]
  exact (trace_cap (first_bound S k c l h) τ).lower (Nat.le_succ j)

include z
theorem static_position (τ : Icc a b) :
    let X := curve S V (P true)
    Static N j (deriv (X τ - (pose Y N τ + V τ)))
      ((K + extraCost K C L*M + 2*Orbit.price C L*M)*(N:ℝ)⁻¹) := by
  intro X
  have d := (trace_cap (omitted_bound z S.positive) τ).add
    (trace_cap (excess_bound S true c l h z) τ)
  have w := static_translation S true c l h τ
  have e : X τ - (pose Y N τ + V τ) =
      Terminal.slice (omitted Y a b N) τ + Terminal.slice (excess S (P true)) τ +
        (solution S (P true)).U τ := by
    unfold X curve
    rw [Pi.add_apply,Pi.add_apply,excess_eq,← omitted_eq]
    abel
  rw [e,add_mul,add_mul,mul_assoc (extraCost K C L)]
  exact d.slope_add (((solution S (P true)).six τ).differentiable (by decide)) w

end

/-! ## Retain the two Fourier traces in the simultaneous nonlinear solve -/

section
open Terminal Frequency Evolution LongPeriod CellFourier Wiener Reconstruction
variable {a b t C L J K M F G : ℝ} {N : ℤ} {j i m : ℕ} {τ : Icc a b}
  {f g : Wiener.Field a b} {p : ℤ → Paths a b}
open Modulation Orbit Release Departure
variable {A B E R : ℝ} {Y : ℝ → ℝ → ℂ} {W : Background Y A B}
  (S : Solver W N a b j C L J) {P : Pair a b} (k : Bool)
  (c : 0 ≤ C) (l : 0 ≤ L) (h : Strong N j P M)
variable (D : Branch) {r d η : ℝ} {X₀ X H U : ℝ → ℝ → ℂ}


structure Joined (Y : ℝ → ℝ → ℂ) (N : ℤ) (a b : ℝ) (j : ℕ)
    (X₀ X H U : ℝ → ℝ → ℂ) (F G : ℝ) : Prop extends Detailed Y N a b (j+1) X₀ X H U F G where
  baseSlope : ∀ t ∈ Icc a b, Static N j (deriv (U t)) (G*(N:ℝ)⁻¹)
  totalSlope : ∀ t ∈ Icc a b, Static N j (deriv (X t - (pose Y N t + H t))) (G*(N:ℝ)⁻¹)

theorem joined_solution (W : Background Y A B) (j : ℕ) :
    ∃ F G η : ℝ, 0 < F ∧ 0 ≤ G ∧ 0 < η ∧ ∀ᶠ N : ℤ in atTop, 0 < N ∧
      ∀ {a b}, PhaseLinear.Dilation A B a b (TwoModes.rate N) → b ≤ 0 →
      ∀ {r}, r^2 ≤ η → Range A B a b N W.δ r ∧
      ∃ X₀ X U, Joined Y N a b j X₀ X (release D Y (N:ℝ)⁻¹ r) U F G := by
  obtain ⟨C,L,J,M,η,c,l,e,m,v,g⟩ := solve_release D W (j+1)
  obtain ⟨E,w,t⟩ := uniform_bounds W (j+1) c l
  obtain ⟨K,d⟩ := sizes W
  obtain ⟨B₀,s,h⟩ := uniform_position W (j+1)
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
    ⟨⟨physical_solution S false (no_motion N a b) (perturb_zero H) f b₀,
      physical_solution S true j₀ (perturb_true H) f b₀,
      tracking S c l d (t S) l₀ e m (no_motion N a b) false,
      tracking S c l d (t S) l₀ e m j₀ true⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩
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
  · intro t p
    exact (static_translation S false c l l₀ ⟨t,p⟩).enlarge
      (mul_le_mul_of_nonneg_right (le_max_right _ _) w₀)
  · intro t p
    have r : 2*Orbit.price C L ≤ gapCost C L :=
      (show 2*Orbit.price C L ≤ 4*Orbit.price C L by linarith [price_nn c l]).trans
        (le_max_right _ _)
    exact (static_position S c l l₀ (h S) H ⟨t,p⟩).enlarge
      (mul_le_mul_of_nonneg_right ((add_le_add_right (mul_le_mul_of_nonneg_right r m) _).trans
        (le_max_left _ _)) w₀)

end

/-! ## One family of histories with geometric and Fourier conclusions -/

section
open Terminal Modulation Orbit Release Departure Reconstruction
variable {Y : ℝ → ℝ → ℂ} {A B a b F G η r t d : ℝ} {N : ℤ} {j : ℕ}
  {W : Background Y A 0} (D : Branch)
variable {X₀ X U : Sequence}

structure Linked (D : Branch) (W : Background Y A 0) (r : ℝ) (j : ℕ)
    (X₀ X U : Sequence) (F G : ℝ) : Prop where
  positive : 0 < F
  nonneg : 0 ≤ G
  runs : ∀ᶠ n : ℤ in atTop,
    let a := A / TwoModes.rate n
    Range A 0 a 0 n W.δ r ∧
    Joined Y n a 0 j (X₀ n) (X n) (release D Y (n:ℝ)⁻¹ r) (U n) F G

theorem linked_sequence (W : Background Y A 0) (j : ℕ) :
    ∃ F G η : ℝ, 0 < F ∧ 0 ≤ G ∧ 0 < η ∧ ∀ {r : ℝ}, r^2 ≤ η →
      ∃ X₀ X U, Linked D W r j X₀ X U F G := by
  classical
  obtain ⟨F,G,η,l,m,v,u⟩ := joined_solution D W j
  refine ⟨F,G,η,l,m,v,?_⟩
  intro r h
  let good (n : ℤ) (x₀ x f : ℝ → ℝ → ℂ) :=
    let a := A / TwoModes.rate n
    Range A 0 a 0 n W.δ r ∧
    Joined Y n a 0 j x₀ x (release D Y (n:ℝ)⁻¹ r) f F G
  have z (n : ℤ) : ∃ x₀ x f, (∃ x₀ x f, good n x₀ x f) → good n x₀ x f := by
    by_cases k : ∃ x₀ x f, good n x₀ x f
    · obtain ⟨x₀,x,f,i⟩ := k
      exact ⟨x₀,x,f,fun _ => i⟩
    exact ⟨0,0,0,fun i => (k i).elim⟩
  choose X₀ X U e using z
  refine ⟨X₀,X,U,l,m,?_⟩
  filter_upwards [u] with n o
  have a := o.1
  have b := PhaseLinear.dilation W.lt.le (show ((n:ℝ))⁻¹ ≠ 0 by positivity)
  rw [zero_div] at b
  obtain ⟨g,y₀,y,h₀,s⟩ := o.2 b le_rfl h
  exact e n ⟨y₀,y,h₀,g,s⟩

def positivePart (X : Sequence) : History := fun n => X n

variable {D : Branch} (v : Linked D W r j X₀ X U F G)
include v
theorem Linked.original : Resolved D W r (j+1)
    (positivePart X₀) (positivePart X) (positivePart U) F G := by
  refine ⟨v.positive,v.nonneg,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually v.runs] with n u
  exact ⟨u.1,u.2.toDetailed⟩

omit v
theorem linked_projection (D : Branch) (W : Background Y A 0) (j : ℕ) (s : PhaseSimple Y A 0) :
    ∃ F G κ : ℝ, 0 < F ∧ 0 ≤ G ∧ 0 < κ ∧ ∀ᶠ d in 𝓝[>] (0:ℝ), D.Matches d ∧
      ∃ X₀ X U, Linked D W (D.cut d) j X₀ X U F G ∧ SimplePhase (positivePart X) A 0 κ := by
  obtain ⟨F,G,η,l,k,u,o⟩ := linked_sequence D W j
  obtain ⟨δ,m,y,p,w⟩ := uniform_chords D W s l
  refine ⟨F,G,m,l,k,p,?_⟩
  filter_upwards [D.prescribed,small_cut D u,small_cut D y] with d q v h
  obtain ⟨X₀,X,U,e⟩ := o v
  exact ⟨q,X₀,X,U,e,w h e.original.paired⟩

end

end Comparison

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Comparison.static_translation
#print axioms MigrationGeometry.Carrier.Comparison.static_position
#print axioms MigrationGeometry.Carrier.Comparison.joined_solution
#print axioms MigrationGeometry.Carrier.Comparison.Linked.original
#print axioms MigrationGeometry.Carrier.Comparison.linked_projection
