import Migration.Carrier.Macroscopic.RescaledTrace

/-! # The three rescaled placement errors after the first comparison -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macroscopic

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Comparison Damped Terminal
variable {a b A B K M S F G ε : ℝ} {N m : ℤ} {i j : ℕ}
  {φ ψ γ : ℝ → ℂ} {p : ℤ → Paths a b}

open Modulation Release Orbit Corrector
variable {Z X Y : ℝ → ℝ → ℂ} {V : Offsets} {H C κ t : ℝ}

theorem low_scaling (n : 0 < N) (u : Static N 1 φ M) (v : Static N 5 φ K) :
    Trace (reduce N φ) (drift⁻¹*M) := by
  have p := static_smul (stretch u n) (((N:ℂ)*(drift:ℂ))⁻¹)
  have e : ‖((N:ℂ)*(drift:ℂ))⁻¹‖ * ((N:ℝ)^1*M) = drift⁻¹*M := by
    rw [norm_inv,norm_mul,Complex.norm_intCast,abs_of_pos (by positivity),
      Complex.norm_of_nonneg drift_pos.le,mul_inv_rev,pow_one,mul_assoc,
      inv_mul_cancel_left₀ (by positivity : (N:ℝ) ≠ 0)]
  rw [e] at p
  exact ⟨p,_,static_smul (stretch v n) (((N:ℂ)*(drift:ℂ))⁻¹)⟩

theorem actual_trace (n : 0 < N) (w : 0 ≤ S) (p : Compared 0 S N 6 κ X Y M) :
    Trace (reduce N (Y S-X S)) (drift⁻¹*M) := by
  have q := p.fourier 0 (by decide)
  rw [zero_jet] at q
  have z : Static N 6 (Y S-X S) M := trace_cap q ⟨S,right_mem_Icc.mpr w⟩
  exact low_scaling n (z.lower (by decide)) (z.lower (by decide))

theorem uniform_trace {f : Site → ℂ} (h : Smooth f) (s : 0 ≤ S) (j : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ {N : ℤ}, 0 < N → Static N j (along f N S) A := by
  obtain ⟨M,t,u⟩ := h.uniform S j
  exact ⟨M,t,fun {_} n => trace_cap (u (Subset.rfl : Icc 0 S ⊆ Icc 0 S) n)
    ⟨S,right_mem_Icc.mpr s⟩⟩

theorem static_position (p : Static N j φ M) (x : ℝ) : ‖φ x‖ ≤ M := by
  simpa only [iteratedDeriv_zero] using p.spatial.bound 0 (Nat.zero_le j) x

end

/-! ## A separate estimate for the fast derivative and the slow connection terms -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Comparison Damped Terminal
variable {a b A B K M S F G ε : ℝ} {N m : ℤ} {i j : ℕ}
  {φ ψ γ : ℝ → ℂ} {p : ℤ → Paths a b}

open Modulation Release Orbit Corrector
variable {Z X Y : ℝ → ℝ → ℂ} {V : Offsets} {H C κ t : ℝ}

variable (h : Phase γ) (w : Forward Z)

def Fast (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (S M : ℝ) :=
  ∀ {N : ℤ}, 0 < N → Static N 0 (along (diff dx (ripple γ Z)) N S) M

include h w
theorem ripple_derivative (s : 0 ≤ S) (N : ℤ) :
    deriv (along (ripple γ Z) N S) =
      along (diff dx (ripple γ Z)) N S +
      (((N:ℝ)⁻¹:ℝ):ℂ) • along (diff dy (ripple γ Z)) N S :=
  funext fun x => ((ripple_smooth h w).in_long s (N:ℝ)⁻¹ x).deriv

theorem ripple_trace (s : 0 ≤ S) (p : Fast γ Z S M) :
    ∃ K, 0 ≤ K ∧ ∀ {N : ℤ}, 0 < N →
      Trace (reduce N (along (ripple γ Z) N S)) (2*drift⁻¹*M + K*(N:ℝ)⁻¹) := by
  have t := ripple_smooth h w
  obtain ⟨A,u,e⟩ := uniform_trace t s 5
  obtain ⟨B,v,d⟩ := uniform_trace (t.diff dy) s 0
  have q := drift_pos
  refine ⟨drift⁻¹*(A+2*B),by positivity,?_⟩
  intro N n
  have z := static_smul (d n) (((N:ℝ)⁻¹:ℝ):ℂ)
  rw [Complex.norm_of_nonneg (by positivity)] at z
  have k := (p n).add z
  rw [← ripple_derivative h w s] at k
  exact (reduced_trace n (t.period n S) (e n).diff (static_position (e n)) k
    (e n).derivative).enlarge (le_of_eq (by ring))

omit h w in
theorem placement_identity (n : 0 < N) (V : Offsets) (S : ℝ) :
    reduce N (Y S) - γ =
      reduce N (Y S - shifted γ Z V N S) + reduce N (along (ripple γ Z) N S) +
        reduce N (V N) := by
  have a : (N:ℂ) ≠ 0 := by exact_mod_cast n.ne'
  have b : (drift:ℂ) ≠ 0 := by exact_mod_cast drift_pos.ne'
  funext x
  simp only [reduce,Pi.sub_apply,Pi.add_apply,shifted,Comparison.reference,Complex.ofReal_mul,
    Complex.ofReal_intCast,inv_mul_cancel_left₀ (by positivity : (N:ℝ) ≠ 0)]
  field_simp
  ring

end

/-! ## Three exactly placed errors and one lower-order remainder -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Comparison Damped Terminal
variable {a b A B K M S F G ε : ℝ} {N m : ℤ} {i j : ℕ}
  {φ ψ γ : ℝ → ℂ} {p : ℤ → Paths a b}

open Modulation Release Orbit Corrector
variable {Z X Y : ℝ → ℝ → ℂ} {V : Offsets} {H C κ t : ℝ}

variable (h : Phase γ) (w : Forward Z)

include h w
theorem placement_bound (s : 0 ≤ S) (p : Fast γ Z S M)
    (f : 0 ≤ F) (g : 0 ≤ G) (c : 0 ≤ C) :
    ∃ K, 0 ≤ K ∧ ∀ {N : ℤ} {V : Offsets} {Y : ℝ → ℝ → ℂ} {H κ : ℝ},
      0 < N → Admissible N 9 (V N) F G →
      Compared 0 S N 6 κ (shifted γ Z V N) Y (C*(N:ℝ)⁻¹+H*|κ|) →
      Trace (reduce N (Y S)-γ)
        (2*drift⁻¹*M + K*(N:ℝ)⁻¹ + drift⁻¹*H*|κ|) := by
  obtain ⟨B,d,e⟩ := ripple_trace h w s p
  have t := drift_pos
  refine ⟨drift⁻¹*(C+F+2*G)+B,by positivity,?_⟩
  intro N V Y H κ n u v
  rw [placement_identity (Z:=Z) n V S]
  exact (((actual_trace n s v).add (e n)).add (reduced_offset n u)).enlarge
    (le_of_eq (by ring))

omit h w
theorem small_inverse_period (k : 0 ≤ K) (e : 0 < ε) :
    ∀ᶠ N : ℤ in atTop, K*(N:ℝ)⁻¹ ≤ ε := by
  obtain ⟨m,t⟩ := exists_int_gt (K/ε)
  have u : 0 < (m:ℝ) := lt_of_le_of_lt (by positivity) t
  filter_upwards [eventually_ge_atTop m] with N v
  have d : (m:ℝ) ≤ N := by exact_mod_cast v
  rw [← div_eq_mul_inv,div_le_iff₀ (u.trans_le d),mul_comm]
  exact (div_le_iff₀ e).mp (t.le.trans d)

end

end Macroscopic

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macroscopic.actual_trace
#print axioms MigrationGeometry.Carrier.Macroscopic.uniform_trace
#print axioms MigrationGeometry.Carrier.Macroscopic.ripple_trace
#print axioms MigrationGeometry.Carrier.Macroscopic.placement_identity
#print axioms MigrationGeometry.Carrier.Macroscopic.placement_bound
