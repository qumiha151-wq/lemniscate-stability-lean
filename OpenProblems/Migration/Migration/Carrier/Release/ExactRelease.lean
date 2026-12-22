import Migration.Carrier.Release.CoupledRelease
import Migration.Carrier.Orbit.PhysicalProfile

/-! # Two exact motions with a shared microscopic translation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Release

section
open Departure Modulation Evolution Wiener
variable {Y : ℝ → ℝ → ℂ} {A B a b t r δ : ℝ} {N : ℤ} {j : ℕ}
  (D : Branch) (d : RegularOn Y (Icc A B)) (w : Modulation.Cyclic Y)
  {F : Room → ℂ} (h : Pattern (Icc A B) δ F)
variable (g : Range A B a b N δ r) {x : ℝ}

variable (c : Control Y (Icc A B) δ)

open Orbit Reconstruction
variable {K M L C J : ℝ} {W : Background Y A B}
  (S : Solver W N a b j C L J) {H : ℝ → ℝ → ℂ} {f : Field a b}

theorem solve_release (W : Background Y A B) (j : ℕ) :
    ∃ C L J M η : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ J ∧ 0 ≤ M ∧ 0 < η ∧
    ∀ᶠ N : ℤ in atTop, 0 < N ∧ ∀ {a b}, PhaseLinear.Dilation A B a b (TwoModes.rate N) →
      b ≤ 0 → ∀ {r}, r^2 ≤ η →
      let H := release D Y (N:ℝ)⁻¹ r
      let R := perturb (a:=a) (b:=b) H
      Range A B a b N W.δ r ∧
      ∃ (S : Solver W N a b j C L J) (P : Pair a b),
        Strong N j P (M*(N:ℝ)⁻¹) ∧ re P = P ∧ equation S R P = 0 ∧ Safe Y N (total S R P) := by
  obtain ⟨C,L,J,T,c,l,u,t,w⟩ := W.solvers j
  obtain ⟨K,k,h⟩ := uniform_bounds W j c l
  obtain ⟨δ,v,_,f⟩ := simultaneous W k
  obtain ⟨η,Z,m,z,s⟩ := release_inputs D W j v
  refine ⟨C,L,J,2*(T+Z),η,c,l,u,by positivity,m,?_⟩
  filter_upwards [w,eventually_small (T+Z) v] with N e y
  refine ⟨e.1,?_⟩
  intro a b g i r p H R
  obtain ⟨⟨S⟩,a₀,d⟩ := e.2 g
  obtain ⟨o,q,x⟩ := s S i p
  refine ⟨o,S,f S (h S) q y ?_⟩
  rw [error_perturb,show 2*(T+Z)*(N:ℝ)⁻¹/2 = T*(N:ℝ)⁻¹ + Z*(N:ℝ)⁻¹ by ring]
  exact (base_bound S t d).add x

end

/-! ## Exact normal laws and a shared bounded microscopic translation -/

section
open Departure Modulation Evolution Wiener
variable {Y : ℝ → ℝ → ℂ} {A B a b t r δ : ℝ} {N : ℤ} {j : ℕ}
  (D : Branch) (d : RegularOn Y (Icc A B)) (w : Modulation.Cyclic Y)
  {F : Room → ℂ} (h : Pattern (Icc A B) δ F)
variable (g : Range A B a b N δ r) {x : ℝ}

variable (c : Control Y (Icc A B) δ)

open Orbit Reconstruction
variable {K M L C J : ℝ} {W : Background Y A B}
  (S : Solver W N a b j C L J) {H : ℝ → ℝ → ℂ} {f : Field a b}

structure Twin (Y : ℝ → ℝ → ℂ) (N : ℤ) (a b : ℝ) (X₀ X H U : ℝ → ℝ → ℂ) (F : ℝ) : Prop where
  base : OrbitLaw N a b X₀
  total : OrbitLaw N a b X
  slow : Tracking Y N a b X₀ 0 U F
  fast : Tracking Y N a b X H U F

theorem twin_solution (W : Background Y A B) (j : ℕ) :
    ∃ F η : ℝ, 0 < F ∧ 0 < η ∧ ∀ᶠ N : ℤ in atTop, 0 < N ∧
      ∀ {a b}, PhaseLinear.Dilation A B a b (TwoModes.rate N) → b ≤ 0 →
      ∀ {r}, r^2 ≤ η → Range A B a b N W.δ r ∧
      ∃ X₀ X U, Twin Y N a b X₀ X (release D Y (N:ℝ)⁻¹ r) U F := by
  obtain ⟨C,L,J,M,η,c,l,e,m,v,g⟩ := solve_release D W j
  obtain ⟨E,w,t⟩ := uniform_bounds W j c l
  obtain ⟨K,d⟩ := sizes W
  have q : 0 < trackingCost A B K C L J E M := by
    have o : 0 < K+E*M := add_pos_of_pos_of_nonneg d.pos
      (mul_nonneg (zero_le_one.trans w) m)
    exact o.trans_le ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨_,η,q,v,?_⟩
  filter_upwards [g] with N z
  refine ⟨z.1,?_⟩
  intro a b y u r p
  obtain ⟨i,S,P,l₀,_,s,f⟩ := z.2 y u p
  let H := release D Y (N:ℝ)⁻¹ r
  have j : Motion N a b H := trace_motion (height_pattern D W.control.base W.cycle W.δ) i
  exact ⟨i,_,_,_,
    physical_solution S false (no_motion N a b) (perturb_zero H) s f,
    physical_solution S true j (perturb_true H) s f,
    tracking S c l d (t S) l₀ e m (no_motion N a b) false,
    tracking S c l d (t S) l₀ e m j true⟩

theorem exact_release {ε : ℝ} (s : 0 < ε) (l : A < B) (p : B ≤ 0)
    (d : RegularOn Y (Icc (A-ε) (B+ε))) (w : Modulation.Cyclic Y) (m : Follows Y (Icc A B)) :
    ∃ F η : ℝ, 0 < F ∧ 0 < η ∧ ∀ᶠ N : ℤ in atTop, 0 < N ∧ ∀ {r}, r^2 ≤ η →
      ∃ X₀ X U, Twin Y N (A/TwoModes.rate N) (B/TwoModes.rate N)
        X₀ X (release D Y (N:ℝ)⁻¹ r) U F := by
  obtain ⟨W⟩ := prepare s l d w m
  obtain ⟨F,η,k,v,h⟩ := twin_solution D W 10
  refine ⟨F,η,k,v,?_⟩
  filter_upwards [h] with N z
  have n := z.1
  have a₁ := PhaseLinear.dilation l.le (show (N:ℝ)⁻¹ ≠ 0 by positivity)
  exact ⟨n,fun u => (z.2 a₁ (div_nonpos_of_nonpos_of_nonneg p a₁.pos.le) u).2⟩

end

/-! ## Cancellation of the common translation in microscopic units -/

section
open Departure Modulation Evolution Wiener
variable {Y : ℝ → ℝ → ℂ} {A B a b t r δ : ℝ} {N : ℤ} {j : ℕ}
  (D : Branch) (d : RegularOn Y (Icc A B)) (w : Modulation.Cyclic Y)
  {F : Room → ℂ} (h : Pattern (Icc A B) δ F)
variable (g : Range A B a b N δ r) {x : ℝ}

variable (c : Control Y (Icc A B) δ)

open Orbit Reconstruction
variable {K M L C J : ℝ} {W : Background Y A B}
  (S : Solver W N a b j C L J) {H : ℝ → ℝ → ℂ} {f : Field a b}
variable {X₀ X U : ℝ → ℝ → ℂ} {R : ℝ} (u : Twin Y N a b X₀ X H U R)

theorem common_shift {x y h z c : ℂ} {l : ℝ} (a : ‖x - (z + h + c)‖ ≤ l)
    (b : ‖y - (z + c)‖ ≤ l) : ‖x - y - h‖ ≤ 2*l := by
  rw [show x-y-h = (x-(z+h+c))-(y-(z+c)) by abel,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add a b)

include u
theorem Twin.positions (p : t ∈ Icc a b) (x : ℝ) :
    ‖X t x - X₀ t x - H t x‖ ≤ 2*(R*(N:ℝ)⁻¹) := by
  have s := u.slow.position t p x
  simp only [Pi.zero_apply,add_zero] at s
  exact common_shift (u.fast.position t p x) s

theorem Twin.tangents (p : t ∈ Ioo a b) (x : ℝ) :
    ‖deriv (X t) x - deriv (X₀ t) x - deriv (H t) x‖ ≤ 2*(R*(N:ℝ)⁻¹) := by
  have s := u.slow.tangent t p x
  have v : deriv ((0 : ℝ → ℝ → ℂ) t) x = 0 := by simp
  rw [v,add_zero] at s
  simpa only [add_zero] using common_shift (x:=deriv (X t) x) (y:=deriv (X₀ t) x)
    (h:=deriv (H t) x) (z:=scaleAt Y N t x * T x) (c:=0)
    (by simpa only [add_zero] using u.fast.tangent t p x)
    (by simpa only [add_zero] using s)

end

end Release

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Release.solve_release
#print axioms MigrationGeometry.Carrier.Release.twin_solution
#print axioms MigrationGeometry.Carrier.Release.exact_release
#print axioms MigrationGeometry.Carrier.Release.Twin.positions
#print axioms MigrationGeometry.Carrier.Release.Twin.tangents
