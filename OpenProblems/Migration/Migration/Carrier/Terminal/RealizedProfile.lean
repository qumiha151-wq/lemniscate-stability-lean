import Migration.Carrier.Terminal.DetailedMotion

/-! # The same true motion has a simple early history and the prescribed terminal expansion (12.8) -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Terminal

section
open Modulation Orbit Release Departure Reconstruction
variable {Y : ℝ → ℝ → ℂ} {A B a b F G η r t d : ℝ} {N : ℤ} {j : ℕ}
  {W : Background Y A 0} (D : Branch)
variable {X₀ X U : History}

structure Resolved (D : Branch) (W : Background Y A 0) (r : ℝ) (j : ℕ)
    (X₀ X U : History) (F G : ℝ) : Prop where
  positive : 0 < F
  nonneg : 0 ≤ G
  runs : ∀ᶠ n : ℕ in atTop,
    let a := A / TwoModes.rate n
    Range A 0 a 0 n W.δ r ∧
    Detailed Y n a 0 j (X₀ n) (X n) (release D Y ((n:ℤ):ℝ)⁻¹ r) (U n) F G

theorem resolved_sequence (W : Background Y A 0) (j : ℕ) :
    ∃ F G η : ℝ, 0 < F ∧ 0 ≤ G ∧ 0 < η ∧ ∀ {r : ℝ}, r^2 ≤ η →
      ∃ X₀ X U, Resolved D W r j X₀ X U F G := by
  classical
  obtain ⟨F,G,η,l,m,v,u⟩ := precise_solution D W j
  refine ⟨F,G,η,l,m,v,?_⟩
  intro r h
  let good (n : ℕ) (x₀ x f : ℝ → ℝ → ℂ) :=
    let a := A / TwoModes.rate n
    Range A 0 a 0 n W.δ r ∧
    Detailed Y n a 0 j x₀ x (release D Y ((n:ℤ):ℝ)⁻¹ r) f F G
  have z (n : ℕ) : ∃ x₀ x f, (∃ x₀ x f, good n x₀ x f) → good n x₀ x f := by
    by_cases k : ∃ x₀ x f, good n x₀ x f
    · obtain ⟨x₀,x,f,i⟩ := k
      exact ⟨x₀,x,f,fun _ => i⟩
    exact ⟨0,0,0,fun i => (k i).elim⟩
  choose X₀ X U e using z
  refine ⟨X₀,X,U,l,m,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually u] with n o
  have a := o.1
  have b := PhaseLinear.dilation W.lt.le (show (((n:ℤ):ℝ))⁻¹ ≠ 0 by positivity)
  rw [zero_div] at b
  obtain ⟨g,y₀,y,h₀,s⟩ := o.2 b le_rfl h
  exact e n ⟨y₀,y,h₀,g,s⟩

variable {D : Branch} (u : Resolved D W r j X₀ X U F G)
include u

theorem Resolved.paired : Paired D W r X₀ X U F := by
  refine ⟨u.positive,?_⟩
  filter_upwards [u.runs] with n g
  simp only [zero_div]
  exact ⟨g.1,by simpa only [train,Int.cast_natCast] using g.2.toTwin⟩

theorem Resolved.terminal :
    ∀ᶠ n : ℕ in atTop,
      (∀ x, ‖U n 0 x‖ ≤ F) ∧
      Spatial j (deriv (U n 0)) (G*(n:ℝ)⁻¹) ∧
      Spatial j (X n 0 - placement Y n (D.trajectory r 0) (U n 0)) (G*(n:ℝ)⁻¹) := by
  filter_upwards [u.runs] with n g
  have a := endpoint_translation (W₀:=W) g.1 g.2
  have b := endpoint_profile (W₀:=W) g.1 g.2
  simpa only [Int.cast_natCast] using And.intro a.1 (And.intro a.2 b)

end

/-! ## Prescribed positive projection, uniform initial simplicity and the full terminal expansion -/

section
open Modulation Orbit Release Departure Reconstruction
variable {Y : ℝ → ℝ → ℂ} {A B a b F G η r t d : ℝ} {N : ℤ} {j : ℕ}
  {W : Background Y A 0} (D : Branch)
variable {X₀ X U : History}

theorem small_cut (h : 0 < η) : ∀ᶠ d in 𝓝[>] (0:ℝ), (D.cut d)^2 ≤ η := by
  have a : Tendsto (fun d => D.cut d^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [D.cut_zero,zero_pow (by decide : 2 ≠ 0)] using
      ((D.cut_cont.tendsto.pow 2).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  exact (a.eventually_lt_const h).mono fun _ l => l.le

theorem projected_sequence (W : Background Y A 0) (j : ℕ) (s : PhaseSimple Y A 0) :
    ∃ F G m : ℝ, 0 < F ∧ 0 ≤ G ∧ 0 < m ∧ ∀ᶠ d in 𝓝[>] (0:ℝ), D.Matches d ∧
      ∃ X₀ X U, Resolved D W (D.cut d) j X₀ X U F G ∧ SimplePhase X A 0 m := by
  obtain ⟨F,G,η,l,k,v,o⟩ := resolved_sequence D W j
  obtain ⟨δ,m,y,p,w⟩ := uniform_chords D W s l
  refine ⟨F,G,m,l,k,p,?_⟩
  filter_upwards [D.prescribed,small_cut D v,small_cut D y] with d q u h
  obtain ⟨X₀,X,U,e⟩ := o u
  exact ⟨q,X₀,X,U,e,w h e.paired⟩

theorem realized_profile {ε : ℝ} (l : 0 < ε) (v : A < 0)
    (h : RegularOn Y (Icc (A-ε) (0+ε))) (w : Modulation.Cyclic Y)
    (m : Follows Y (Icc A 0)) (s : PhaseSimple Y A 0) :
    ∃ (W : Background Y A 0) (D : Branch) (F G κ : ℝ),
      0 < F ∧ 0 ≤ G ∧ 0 < κ ∧ ∀ᶠ d in 𝓝[>] (0:ℝ),
      D.Matches d ∧ ∃ X₀ X U, Resolved D W (D.cut d) 10 X₀ X U F G ∧
        SimplePhase X A 0 κ ∧
        (∀ t ∈ Ioo A 0,
          (∀ᶠ n : ℕ in atTop, Gap.Embedded (Orbit.reduced X t n)) ∧
          Tendsto (fun n => Repeat.length (Orbit.reduced X t n)) atTop
            (𝓝 (Repeat.length (Y t)/drift))) ∧
        ∀ᶠ n : ℕ in atTop, (∀ x, ‖U n 0 x‖ ≤ F) ∧
          Spatial 6 (deriv (U n 0)) (G*(n:ℝ)⁻¹) ∧
          Spatial 6 (X n 0 - placement Y n (D.trajectory (D.cut d) 0) (U n 0)) (G*(n:ℝ)⁻¹) := by
  obtain ⟨W⟩ := prepare l v h w m
  obtain ⟨Z,_⟩ := Branch.exists_branch 10
  obtain ⟨F,G,κ,a,b,k,q⟩ := projected_sequence Z W 10 s
  refine ⟨W,Z,F,G,κ,a,b,k,?_⟩
  filter_upwards [q] with d o
  obtain ⟨p,X₀,X,U,e,j⟩ := o
  refine ⟨p,X₀,X,U,e,j,?_,?_⟩
  · intro t ht
    have f := e.paired.start_slice ht (s _ (Ioo_subset_Icc_self ht))
    exact ⟨f.1,f.2.1⟩
  filter_upwards [e.terminal] with n u
  exact ⟨u.1,u.2.1.lower (by decide),u.2.2.lower (by decide)⟩

end

end Terminal

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Terminal.resolved_sequence
#print axioms MigrationGeometry.Carrier.Terminal.Resolved.paired
#print axioms MigrationGeometry.Carrier.Terminal.Resolved.terminal
#print axioms MigrationGeometry.Carrier.Terminal.projected_sequence
#print axioms MigrationGeometry.Carrier.Terminal.realized_profile
