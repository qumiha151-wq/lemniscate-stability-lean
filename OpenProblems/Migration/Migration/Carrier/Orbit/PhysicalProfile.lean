import Migration.Carrier.Orbit.CommonPlacement

/-! # Exact periodic motion and quantitative tracking of absolute position and velocity -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Orbit

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j : ℕ}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

open Modulation

variable (m : Fin 5)

variable {K : ℝ}

variable {R : Section a b} 

variable {t : ℝ} (τ : Icc a b) (x : ℝ)

variable {W : ℝ} (u : Cap N j f M) (v : Mass N j f W)

variable (h : 0 ≤ C) (l : 0 ≤ L) (d : Sizes D K)

variable {E : ℝ} (H : Bounds S E) (p : Strong N j P (M*(N:ℝ)⁻¹))

structure Tracking (Y : ℝ → ℝ → ℂ) (N : ℤ) (a b : ℝ)
    (X V U : ℝ → ℝ → ℂ) (F : ℝ) : Prop where
  size : ∀ t ∈ Icc a b, ∀ x, ‖U t x‖ ≤ F
  slope : ∀ t ∈ Icc a b, ∀ x, ‖deriv (U t) x‖ ≤ F*(N:ℝ)⁻¹
  near : ∀ t ∈ Icc a b, ∀ x, ‖X t x - (center Y N t x + V t x)‖ ≤ F
  position : ∀ t ∈ Icc a b, ∀ x, ‖X t x - (pose Y N t x + V t x + U t x)‖ ≤ F*(N:ℝ)⁻¹
  tangent : ∀ t ∈ Ioo a b, ∀ x,
    ‖deriv (X t) x - (scaleAt Y N t x*T x + deriv (V t) x)‖ ≤ F*(N:ℝ)⁻¹

def trackingCost (A B K C L J E M : ℝ) :=
  max (max (2*(C*(duration A B*M))) (2*cost C L*M))
    (max (peakCost K C J*M + spanCost K C L M A B) (max (twinMargin K C L J M) (K+E*M)))

include d H h l p in
theorem tracking (e : 0 ≤ J) (m : 0 ≤ M) {V : ℝ → ℝ → ℂ} (r : Motion N a b V) (k : Bool) :
    Tracking Y N a b (curve S V (P k)) V (solution S (P false)).U
      (trackingCost A B K C L J E M) := by
  have n := S.positive
  have a₀ : trackingCost A B K C L J E M ≤ trackingCost A B K C L J E M := le_rfl
  conv at a₀ => lhs; unfold trackingCost
  simp only [max_le_iff] at a₀
  obtain ⟨⟨w₀,w₁⟩,w₂,w₃,w₄⟩ := a₀
  have t : 0 ≤ (N:ℝ)⁻¹ := by positivity
  refine ⟨fun s hs x => (translation_size S ⟨s,hs⟩ x h p).trans w₀,
    fun s hs x => (translation_slope S ⟨s,hs⟩ x h l p).trans (mul_le_mul_of_nonneg_right w₁ t),
    ?_, fun s hs x => (paired_position S ⟨s,hs⟩ x h l d p e m k V).trans
      (mul_le_mul_of_nonneg_right w₃ t),?_⟩
  · intro s hs x
    have a₁ := paired_window S ⟨s,hs⟩ x h l d p e m k 0 (show ‖(0:ℂ)‖ ≤ 0 from norm_zero.le)
    rw [zero_add] at a₁
    refine le_trans ?_ (a₁.trans w₂)
    apply le_of_eq
    congr 1
    simp only [curve,Pi.add_apply,add_zero]
    abel
  intro s hs x
  exact (paired_slope S ⟨s,Ioo_subset_Icc_self hs⟩ x d H p k r hs).trans
    (mul_le_mul_of_nonneg_right w₄ t)

end

/-! ## Existence of exact normal motion with a quantitative microscopic profile -/

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j : ℕ}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

open Modulation

variable (m : Fin 5)

variable {K : ℝ}

variable {R : Section a b} 

variable {t : ℝ} (τ : Icc a b) (x : ℝ)

variable {W : ℝ} (u : Cap N j f M) (v : Mass N j f W)

variable (h : 0 ≤ C) (l : 0 ≤ L) (d : Sizes D K)

variable {E : ℝ} (H : Bounds S E) (p : Strong N j P (M*(N:ℝ)⁻¹))

theorem quantitative_background (D : Background Y A B) (j : ℕ) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ N : ℤ in atTop, 0 < N ∧
      ∀ {a b}, PhaseLinear.Dilation A B a b (TwoModes.rate N) →
      ∃ X U, OrbitLaw N a b X ∧ Tracking Y N a b X 0 U F := by
  obtain ⟨C,L,J,M,c,l,e,m,g⟩ := solve_background D j
  obtain ⟨E,w,t⟩ := uniform_bounds D j c l
  obtain ⟨K,d⟩ := sizes D
  have q : 0 < trackingCost A B K C L J E M := by
    have v : 0 < K+E*M := add_pos_of_pos_of_nonneg d.pos
      (mul_nonneg (zero_le_one.trans w) m)
    exact v.trans_le ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨_,q,?_⟩
  filter_upwards [g] with N z
  refine ⟨z.1,?_⟩
  intro a b y
  obtain ⟨S,P,u,_,r,f⟩ := z.2 y
  exact ⟨_,_,physical_solution S false (no_motion N a b) (no_layer false) r f,
    tracking S c l d (t S) u e m (no_motion N a b) false⟩

theorem physical_profile {ε : ℝ} (s : 0 < ε) (l : A < B)
    (h : RegularOn Y (Icc (A-ε) (B+ε))) (p : Modulation.Cyclic Y) (f : Follows Y (Icc A B)) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ N : ℤ in atTop, 0 < N ∧ ∃ X U,
      let a := A / TwoModes.rate N
      let b := B / TwoModes.rate N
      OrbitLaw N a b X ∧ Tracking Y N a b X 0 U F := by
  obtain ⟨D⟩ := prepare s l h p f
  obtain ⟨F,k,u⟩ := quantitative_background D 0
  refine ⟨F,k,?_⟩
  filter_upwards [u] with N z
  have n := z.1
  exact ⟨n,z.2 (PhaseLinear.dilation l.le (show (N:ℝ)⁻¹ ≠ 0 by positivity))⟩

end

end Orbit

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orbit.tracking
#print axioms MigrationGeometry.Carrier.Orbit.quantitative_background
#print axioms MigrationGeometry.Carrier.Orbit.physical_profile
