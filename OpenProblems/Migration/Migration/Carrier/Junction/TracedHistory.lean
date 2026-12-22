import Migration.Carrier.Junction.SpatialTraces

/-! # Retaining joint regularity at the end of the long time interval -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Junction

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Damped Terminal
open Modulation Release Orbit Macroscopic
variable {a b A B S C E F G J K L M r t x κ : ℝ} {N : ℤ} {j i : ℕ}
  {X Y Z H : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {f g : Wiener.Field a b}

open Departure
variable {W : Background Y A B} {D : Branch}
  {P : Wiener.Pair a b} (T : Solver W N a b j C L J)
  (c : 0 ≤ C) (l : 0 ≤ L) (p : Strong N j P M)


theorem restrict_continuous (h : Continuous (Function.uncurry X)) :
    Continuous (Release.read (a:=a) (b:=b) X) :=
  h.comp (show Continuous (fun y : Cylinder a b => ((y.1:ℝ),y.2)) from
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

include c l p

theorem spatial_shift : SmoothInSpace a b j (Orbit.shift T (P true)) := by
  let V := solution T (P true)
  have u : Continuous (Release.read (a:=a) (b:=b) V.U) :=
    restrict_continuous (X:=V.U) (horizontal_cont (N:=N) (r:=0) (y:=V.y) (j:=j)
      V.le (solution_jets T (P true) (r:=0) (by decide)))
  obtain ⟨K,_,z⟩ := uniform_position W j
  have i : SmoothInSpace a b (j+1) V.U :=
    SpatialTrace.primitive u (fun τ => (V.six τ).differentiable (by decide))
      (slope_eq T (P true)) (SpatialTrace.of_cap T.positive (first_bound T true c l p))
  have y : Release.read (a:=a) (b:=b) (Orbit.shift T (P true)) =
      Release.read V.U + excess T (P true) := funext fun q => congrFun (excess_eq T _ q.1) q.2
  unfold SmoothInSpace
  rw [y]
  exact (i.lower (Nat.le_succ j)).add (SpatialTrace.of_cap T.positive
    (excess_bound T true c l p (z T)))

theorem spatial_curve (h : SmoothInSpace a b j H) :
    SmoothInSpace a b j (curve T H (P true)) := by
  have k := (track_smooth N W.control.base (fun _ e => T.range e)).trace j
  exact (k.add h).add (spatial_shift T c l p)

theorem velocity_curve (q : Motion N a b H)
    (m : layer (a:=a) (b:=b) N j (Release.perturb H) K) :
    HasVelocity a b (curve T H (P true)) := by
  obtain ⟨E,_,f⟩ := uniform_bounds W j c l
  have u := f T
  have v : Continuous (Orbit.project 4 (total T (Release.perturb H) P) true) := by
    rw [total,project_add,project_add]
    exact (field_regular T.positive (((u.base 4).add (m 4)).add (u.operation p 4)).total).1
  refine ⟨_,v,?_⟩
  intro τ i x
  have g := (((track_motion T).add q).add (shift_motion T (P true))).time τ i x
  exact g.hasDerivAt.congr_deriv
    (congrArg (Orbit.component 4) (curve_fields T τ x true P q (perturb_true H) i))

theorem regular_history (h : Release.Range A B a b N W.δ r) :
    let H := release D Y (N:ℝ)⁻¹ r
    SmoothInSpace a b j (curve T H (P true)) ∧ HasVelocity a b (curve T H (P true)) := by
  obtain ⟨_,_,z⟩ := release_bounds D W.control.base W.cycle W.δ j
  obtain ⟨_,_,m⟩ := release_layer D W.control.base W.cycle W.δ j
  exact ⟨spatial_curve T c l p ((SpatialTrace.of_cap T.positive
      (z h).2.1.sup).lower (Nat.le_add_right _ _)),
    velocity_curve T c l p (z h).1 (m h)⟩

end

/-! ## Selection with joint traces, prescribed projection and simplicity -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Damped Terminal
open Modulation Release Orbit Macroscopic
variable {a b A B S C E F G J K L M r t x κ : ℝ} {N : ℤ} {j i : ℕ}
  {X Y Z H : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {f g : Wiener.Field a b}

open Departure Comparison
variable (D : Branch)

structure RegularPiece (a b : ℝ) (j : ℕ) (X : ℝ → ℝ → ℂ) : Prop where
  spatial : SmoothInSpace a b j X
  velocity : HasVelocity a b X

/-- The coupled selection must keep the time traces of the actual solution.
Bounds on each fixed spatial slice alone would not identify a boundary value. -/
theorem traced_solution (W : Background Y A B) (j : ℕ) :
    ∃ F G η : ℝ, 0 < F ∧ 0 ≤ G ∧ 0 < η ∧ ∀ᶠ N : ℤ in atTop, 0 < N ∧
      ∀ {a b}, PhaseLinear.Dilation A B a b (TwoModes.rate N) → b ≤ 0 →
      ∀ {r}, r^2 ≤ η → Range A B a b N W.δ r ∧
      ∃ X₀ X U, Joined Y N a b j X₀ X (release D Y (N:ℝ)⁻¹ r) U F G ∧
        RegularPiece a b (j+1) X := by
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
    ⟨⟨⟨physical_solution S false (no_motion N a b) (perturb_zero H) f b₀,
      physical_solution S true j₀ (perturb_true H) f b₀,
      tracking S c l d (t S) l₀ e m (no_motion N a b) false,
      tracking S c l d (t S) l₀ e m j₀ true⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩,?_⟩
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
  exact (regular_history S c l l₀ i (D:=D)).elim RegularPiece.mk

def Traced (A : ℝ) (j : ℕ) (X : Comparison.Sequence) : Prop :=
  ∀ᶠ n : ℤ in atTop, RegularPiece (A / TwoModes.rate n) 0 j (X n)

theorem traced_sequence (W : Background Y A 0) (j : ℕ) :
    ∃ F G η : ℝ, 0 < F ∧ 0 ≤ G ∧ 0 < η ∧ ∀ {r : ℝ}, r^2 ≤ η →
      ∃ X₀ X U, Linked D W r j X₀ X U F G ∧ Traced A (j+1) X := by
  classical
  obtain ⟨F,G,η,l,m,v,u⟩ := traced_solution D W j
  refine ⟨F,G,η,l,m,v,?_⟩
  intro r h
  let good (n : ℤ) (x₀ x f : ℝ → ℝ → ℂ) :=
    let a := A / TwoModes.rate n
    Range A 0 a 0 n W.δ r ∧
    Joined Y n a 0 j x₀ x (release D Y (n:ℝ)⁻¹ r) f F G ∧ RegularPiece a 0 (j+1) x
  have z (n : ℤ) : ∃ x₀ x f, (∃ x₀ x f, good n x₀ x f) → good n x₀ x f := by
    by_cases k : ∃ x₀ x f, good n x₀ x f
    · obtain ⟨x₀,x,f,i⟩ := k
      exact ⟨x₀,x,f,fun _ => i⟩
    exact ⟨0,0,0,fun i => (k i).elim⟩
  choose X₀ X U e using z
  suffices o : ∀ᶠ n : ℤ in atTop, good n (X₀ n) (X n) (U n) from
    ⟨X₀,X,U,⟨l,m,o.mono (fun _ q => ⟨q.1,q.2.1⟩)⟩,o.mono (fun _ q => q.2.2)⟩
  filter_upwards [u] with n o
  have a := o.1
  have b := PhaseLinear.dilation W.lt.le (show ((n:ℝ))⁻¹ ≠ 0 by positivity)
  rw [zero_div] at b
  obtain ⟨g,y₀,y,h₀,s⟩ := o.2 b le_rfl h
  exact e n ⟨y₀,y,h₀,g,s⟩

theorem traced_projection (D : Branch) (W : Background Y A 0) (j : ℕ) (s : PhaseSimple Y A 0) :
    ∃ F G κ : ℝ, 0 < F ∧ 0 ≤ G ∧ 0 < κ ∧ ∀ᶠ d in 𝓝[>] (0:ℝ), D.Matches d ∧
      ∃ X₀ X U, Linked D W (D.cut d) j X₀ X U F G ∧ Traced A (j+1) X ∧
        SimplePhase (positivePart X) A 0 κ := by
  obtain ⟨F,G,η,l,k,u,o⟩ := traced_sequence D W j
  obtain ⟨δ,m,y,p,w⟩ := uniform_chords D W s l
  refine ⟨F,G,m,l,k,p,?_⟩
  filter_upwards [D.prescribed,small_cut D u,small_cut D y] with d q v h
  obtain ⟨X₀,X,U,e,t⟩ := o v
  exact ⟨q,X₀,X,U,e,t,w h e.original.paired⟩

end

end Junction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Junction.regular_history
#print axioms MigrationGeometry.Carrier.Junction.traced_projection
