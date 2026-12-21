import Migration.Carrier.PhysicalDefect

/-! # A family of closed smooth approximate immersions over the full quadratic time window -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable {τ t x : ℝ} {n : ℕ}

theorem steps (p : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧ (n:ℝ)⁻¹ ∈ Icc (-δ) δ := by
  have z : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  exact eventually_atTop.1 ((eventually_gt_atTop 0).and
    (z.eventually (Icc_mem_nhds (neg_neg_of_pos p) p)))

def window (n : ℕ) (J : Set ℝ) := {τ | slowTime (n:ℝ)⁻¹ τ ∈ J}

theorem window_eq (hn : 0 < n) (D : ℝ) :
    window n (Icc (-D) 0) = Icc (-(n:ℝ)^2*D/clockFactor) 0 := by
  have v : (n:ℝ) ≠ 0 := by positivity
  ext τ
  change slowTime (n:ℝ)⁻¹ τ ∈ Icc (-D) 0 ↔ _
  rw [physical_window (inv_ne_zero v)]
  have j : -D/(clockFactor*((n:ℝ)⁻¹)^2) = -(n:ℝ)^2*D/clockFactor := by
    field_simp [clock_pos.ne']
  rw [j]

def approx (Y : ℝ → ℝ → ℂ) (n : ℕ) := track Y (n:ℝ)⁻¹

theorem approximate (c : IsCompact J) (d : RegularOn Y J) (r : Cyclic Y) (g : Follows Y J) :
    ∃ (N : ℕ) (l H : ℝ), 0 < l ∧
      (∀ n ≥ N, ∀ τ, Function.Periodic (approx Y n τ) ((n:ℝ)*(2*π))) ∧
      (∀ n ≥ N, ∀ s ∈ window n J, ∀ x,
        ContDiffAt ℝ ∞ (Function.uncurry (approx Y n)) (s,x) ∧
        ‖deriv (approx Y n s) x‖ ∈ Icc l H) ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n ≥ N, ∀ s ∈ window n J, ∀ x,
        ‖iteratedDeriv k (normalDefect (approx Y n) s) x‖ ≤ C/(n:ℝ)^2 := by
  obtain ⟨δ,h⟩ := d.control c
  obtain ⟨N,j⟩ := steps h.pos
  obtain ⟨l,H,p,v⟩ := h.immersed r
  have b (n : ℕ) (hn : N ≤ n) : (n:ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (j n hn).1.ne')
  refine ⟨N,l,H,p,fun n hn => r.closed (j n hn).1,?_,?_⟩
  · exact fun n hn s hs x =>
      ⟨d.track_smooth hs x,v _ (j n hn).2 (b n hn) s hs x⟩
  · intro k
    obtain ⟨C,q,f⟩ := h.spatial_error r g c k
    refine ⟨C,q,?_⟩
    intro n hn s hs x
    rw [div_eq_mul_inv,← inv_pow]
    exact f _ (j n hn).2 (b n hn) s hs x

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.steps
#print axioms MigrationGeometry.Carrier.Modulation.window_eq
#print axioms MigrationGeometry.Carrier.Modulation.approximate
