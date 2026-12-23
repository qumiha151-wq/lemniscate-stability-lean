import Migration.Carrier.SpatialDifference.OddBandCancellation

/-! # The off-turn estimates in (4.9) through two spatial derivatives at the exact e-scale -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace SpatialDifference

section
variable {m i j h k : ℕ} {x A B C D : ℝ} {f g : ℕ → ℂ} {z : ℂ}
open HeatFourier TimeFourier
variable {s α N ξ : ℝ} {J : ℕ}
open SlowHeat
variable {F : ℝ → ℂ} {u d : ℝ}
namespace LocalOdd
variable {a : ℕ} {q t D M : ℝ}
open HeatFourier.Odd Finset
variable {θ e : ℝ} {G : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}
variable {F₀ : ℝ → ℝ → ℝ}

theorem multiply_local (n : 0<m) (c : 2*(m:ℝ)≤N) (w : α∈Set.Icc (0:ℝ) (1/2))
    (l : k≤J) (p : a≤2) (d : 0≤D) (y : φ = shape a θ)
    (h : Records k N α A F₀ (density (smoothBand m n) J 0 α D φ))
    (v : Continuous G) (b : 0≤B) (z : ∀ q, |G q| ≤ B*sin q^2) :
    Records k N α (37 * price 2 a J k * (D/m) * B)
      (fun t q => F₀ t q * G q)
      (fun ξ q => density (smoothBand m n) J 0 α D φ ξ q * ↑(G q)) := by
  have r (q : ℝ) : |G q|≤B := by
    apply (z q).trans (mul_le_of_le_one_right b ?_)
    nlinarith [sin_sq_add_cos_sq q,sq_nonneg (cos q)]
  have u := h.times v r
  refine ⟨u.cont,fun ξ q => ?_,u.exact_at⟩
  rw [y,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (z q) (norm_nonneg _)).trans
  rw [mul_comm _ (B*sin q^2),mul_assoc B]
  exact (mul_le_mul_of_nonneg_left (sharp n c w l p d θ ξ q) b).trans_eq (by ring)

/-- An angular factor can be supported on any closed region away from the turns. -/
theorem away {δ : ℝ} (v : 0<δ) (b : 0≤B) (r : ∀ q, |G q|≤B)
    (s : ∀ q, G q ≠ 0 → δ≤|sin q|) (q : ℝ) : |G q| ≤ B/δ^2 * sin q^2 := by
  by_cases y : G q=0
  · rw [y,abs_zero]; positivity
  apply (r q).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),←sq_abs (sin q)]
  gcongr
  exact s q y

end LocalOdd

end

/-! ## All three cutoff estimates with the common size D divided by the bandwidth -/

section
variable {m i j h k : ℕ} {x A B C D : ℝ} {f g : ℕ → ℂ} {z : ℂ}
open HeatFourier TimeFourier
variable {s α N ξ : ℝ} {J : ℕ}
open SlowHeat
variable {F : ℝ → ℂ} {u d : ℝ}
namespace LocalOdd
variable {a : ℕ} {q t D M : ℝ}
open HeatFourier.Odd Finset
variable {θ e : ℝ} {G : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}

structure Bounds (S : Band) (J k : ℕ) (N α e D B R : ℝ) (G : ℝ → ℝ) : Prop where
  value : Records k N α (37 * price 2 0 J k * R * B)
    (fun t q => (field S J e D height t q - S.limit e D * sin q) * G q)
    (fun ξ q => density S J 0 α D height ξ q * ↑(G q))
  first : Records k N α (37 * price 2 1 J k * R * B)
    (fun t q => (field S J e D Odd.slope t q - S.limit e D * cos q) * G q)
    (fun ξ q => density S J 0 α D Odd.slope ξ q * ↑(G q))
  second : Records k N α (37 * price 2 2 J k * R * B)
    (fun t q => (field S J e D bend t q + S.limit e D * sin q) * G q)
    (fun ξ q => density S J 0 α D bend ξ q * ↑(G q))

theorem off_turns (n : 0<m) (c : 2*(m:ℝ)≤N) (w : α∈Set.Icc (0:ℝ) (1/2))
    (r : 1≤k) (l : k+1≤J) (d : 0≤D) (v : Continuous G) (b : 0≤B)
    (z : ∀ q, |G q| ≤ B*sin q^2) (e : ℝ) :
    Bounds (smoothBand m n) J k N α e D B (D/m) G := by
  have h : 2≤N := by linarith [show 1≤(m:ℝ) by exact_mod_cast n]
  have s : (smoothBand m n).cap ≤ N^2 := pow_le_pow_left₀ (by positivity) c _
  obtain ⟨a₀,a₁,a₂,_⟩ := Odd.global (smoothBand m n) d w h s r l e
  have j : k≤J := by omega
  exact ⟨multiply_local n c w j (Nat.zero_le _) d shapes.1 a₀ v b z,
    multiply_local n c w j (by norm_num : 1≤2) d shapes.2.1 a₁ v b z,
    multiply_local n c w j le_rfl d shapes.2.2 a₂ v b z⟩

theorem Bounds.mono {S : Band} (h : Bounds S J k N α e D B A G)
    (b : 0≤B) (u : A≤C) : Bounds S J k N α e D B C G := by
  have i (a : ℕ) : 37 * price 2 a J k * A * B ≤ 37 * price 2 a J k * C * B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u
      (mul_nonneg (by norm_num) (price_pos _ _ _ _).le)) b
  exact ⟨h.value.mono (i 0),h.first.mono (i 1),h.second.mono (i 2)⟩

end LocalOdd

end

/-! ## The localized e-scale estimates of (4.9) using the exact problem parameters -/

section
variable {m i j h k : ℕ} {x A B C D : ℝ} {f g : ℕ → ℂ} {z : ℂ}
open HeatFourier TimeFourier
variable {s α N ξ : ℝ} {J : ℕ}
open SlowHeat
variable {F : ℝ → ℂ} {u d : ℝ}
namespace LocalOdd
variable {a : ℕ} {q t D M : ℝ}
open HeatFourier.Odd Finset
variable {θ e : ℝ} {G : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}
open SlowHeat.Parameters
variable {κ δ : ℝ}

def selected (N : ℝ) (p : 0<N) := smoothBand (count N) (count_pos p)

theorem cutoff_size (n : 16≤N) : 2*(count N:ℝ) ≤ N := by
  have h : 1≤N := by linarith
  have u := rpow_le_rpow_of_exponent_le h (by norm_num : (46/100:ℝ) ≤ 1)
  rw [rpow_one] at u
  have a : 0<N := by linarith
  have v : (2*(count N:ℝ))^2 ≤ 16*N^(46/100:ℝ) :=
    cap_bound h (B:=selected N a) rfl
  nlinarith

theorem limit_size (n : 1≤N) (a : admissible κ) {S : Band} (c : S.m = count N) :
    base N κ ≤ S.limit (base N κ) (peak N) ∧ S.limit (base N κ) (peak N) ≤ 5*base N κ := by
  have p := zero_lt_one.trans_le n
  obtain ⟨u,h⟩ := S.limit_small (peak_pos p).le (base N κ)
  have v : 1≤(S.m:ℝ) := by exact_mod_cast S.pos
  have l := relative_size n a
  rw [←c] at l
  refine ⟨u,h.trans ?_⟩
  rw [show 5*base N κ = base N κ + 4*base N κ by ring,add_le_add_iff_left,
    div_le_iff₀ (by positivity)]
  linarith only [l,mul_le_mul_of_nonneg_right
    (show (S.m:ℝ)≤(S.m:ℝ)^2 by nlinarith) (base_pos p κ).le]

theorem at_scale (n : 16≤N) (a : admissible κ) (w : α∈Set.Icc (0:ℝ) (1/2))
    (r : 1≤k) (l : k+1≤J) (v : Continuous G) (b : 0≤B)
    (y : 0<δ) (u : ∀ q, |G q|≤B) (s : ∀ q, G q ≠ 0 → δ≤|sin q|) :
    let S := selected N (by linarith)
    let e := base N κ
    let D := peak N
    e ≤ S.limit e D ∧ S.limit e D ≤ 5*e ∧ Bounds S J k N α e D (B/δ^2) e G := by
  have p : 0<N := by linarith
  have c : 1≤N := by linarith
  have i := count_pos p
  have h := limit_size c a (S:=selected N p) rfl
  refine ⟨h.1,h.2,?_⟩
  have m := off_turns i (cutoff_size n) w r l (peak_pos p).le v
    (by positivity : 0≤B/δ^2) (away y b u s) (base N κ)
  apply m.mono (by positivity)
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact relative_size c a

end LocalOdd

end

end SpatialDifference

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SpatialDifference.LocalOdd.multiply_local
#print axioms MigrationGeometry.Carrier.SpatialDifference.LocalOdd.away
#print axioms MigrationGeometry.Carrier.SpatialDifference.LocalOdd.off_turns
#print axioms MigrationGeometry.Carrier.SpatialDifference.LocalOdd.at_scale
