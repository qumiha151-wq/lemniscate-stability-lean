import Migration.Carrier.TimeSynthesis.ShiftedTime

/-! # Moving multipliers and exact restoration of the physical mass -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TimeSynthesis

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {i j k J : ℕ} {A B C H R S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open TimeAlgebra
variable {X : ℝ → ℝ} {F : ℝ → ℝ → ℂ} {ℓ : ℕ}
variable {Y : ℝ → ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {q : ℝ}
variable {M : ℝ → ℝ → ℂ} {P : ℝ → ℝ → ℂ} {K : ℝ}

structure Multiplier (N A S : ℝ) (M : ℝ → ℝ → ℂ) : Prop where
  cont : ∀ δ ∈ Icc (lower N) (upper N), Continuous (fun q => M q δ)
  bound : ∀ q, Admits N A S (M q)
  size : 0≤A
  scale : 1≤S

def product (M P : ℝ → ℝ → ℂ) (η q δ : ℝ) := P η q*M q δ

theorem Multiplier.product_slices (h : Multiplier N A S M) (p : 0≤K)
    (u : Continuous (Function.uncurry P)) (b : ∀ η q, ‖P η q‖≤K*X η) :
    Slices N (K*A) S X (product M P) := by
  refine ⟨fun δ r => u.mul ((h.cont δ r).comp continuous_snd),?_,
    mul_nonneg p h.size,h.scale⟩
  intro η q δ r
  apply ((h.bound q δ r).scale (P η q)).mono _ le_rfl
  exact (mul_le_mul_of_nonneg_right (b η q) h.size).trans_eq (by ring)

theorem product_time (M P : ℝ → ℝ → ℂ) (d : ℝ → ℝ) (t q : ℝ) :
    realize d (product M P) t q = M q (d t)*inverse (fun η => P η q) t := by
  rw [realize,←inverse_scale]
  exact congrArg (fun f => inverse f t) (funext fun η => mul_comm _ _)

theorem Multiplier.action (h : Multiplier N A S M) (p : 0≤K)
    (u : Continuous (Function.uncurry P)) (b : ∀ η q, ‖P η q‖≤K*weight ℓ k N η)
    (n : 2≤N) (r : k+48≤J) (v : Parameters.Control J N B c d l) (a : 2≤k) (m : ℓ≤2) :
    Swept d l (product M P) (cost J k N B c (K*A) S) (weight ℓ k N) ∧
    ∀ t q, inverse (fun ξ => spectrum d l (product M P) ξ q) t =
      M q (d t)*inverse (fun η => P η q) t := by
  have z := (h.product_slices p u b).weighted n r v a m
  exact ⟨z,fun t q => (z.exact_at _ _).trans (product_time _ _ _ t q)⟩

end

/-! ## Uniform moving multipliers for the lower radius, the upper radius and the thickness -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open MovingDensity
variable {x y K : ℝ} {w : ℂ} {P : Split}
variable {m δ : ℝ} {D : ℝ → Split} {X : ℝ → ℝ}
variable {G : ℝ → ℝ → ℝ → ℂ} {L : ℝ} {ℓ : ℕ}

def ratio (x q δ : ℝ) := (R x q:ℂ)/(R δ q:ℂ)

def share (q δ : ℝ) := (δ:ℂ)/(R δ q:ℂ)

theorem inside_pos (n : 0<N) (r : δ ∈ Icc (lower N) (upper N)) : 0<δ :=
  lt_of_lt_of_le (rpow_pos_of_pos n _) r.1

theorem ratio_cont (x : ℝ) (a : 0<δ) : Continuous (fun q => ratio x q δ) :=
  (Complex.continuous_ofReal.comp (radius_cont x)).div
    (Complex.continuous_ofReal.comp (radius_cont δ))
    (fun q => Complex.ofReal_ne_zero.mpr (radius_positive a q).ne')

theorem ray_radius (δ q t : ℝ) : (R (δ*exp t) q:ℂ) = rayR δ q t := by
  simp [R,rayR,MovingDensity.factor]

theorem upper_ratio (n : 0<N) :
    Multiplier N (N^(24/100:ℝ)) 16 (ratio (upper N)) := by
  refine ⟨fun _ r => ratio_cont _ (inside_pos n r),?_,by positivity,by norm_num⟩
  intro q δ r
  unfold localize
  simp only [ratio,ray_radius]
  exact upper_multiplier n r.1 r.2 q

theorem lower_ratio (n : 0<N) :
    Multiplier N 1 16 (ratio (lower N)) := by
  refine ⟨fun _ r => ratio_cont _ (inside_pos n r),?_,zero_le_one,by norm_num⟩
  intro q δ r
  unfold localize
  simp only [ratio,ray_radius,div_eq_mul_inv]
  have a := inside_pos n r
  apply ((rayR_inv a q).scale _).mono _ le_rfl
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (radius_positive
    (show 0<lower N from rpow_pos_of_pos n _) q),← div_eq_mul_inv,
    div_le_one (radius_positive a q)]
  exact add_le_add_right r.1 _

theorem share_bound (n : 0<N) : Multiplier N 1 17 share := by
  refine ⟨fun δ r => continuous_const.div
    (Complex.continuous_ofReal.comp (radius_cont δ))
    (fun q => Complex.ofReal_ne_zero.mpr (radius_positive (inside_pos n r) q).ne'),
    ?_,zero_le_one,by norm_num⟩
  intro q δ r
  unfold localize
  simp only [share,ray_radius,div_eq_mul_inv]
  have a := inside_pos n r
  apply ((path_control a).mul (rayR_inv a q)).mono _ (by norm_num)
  rw [← div_eq_mul_inv,div_le_one (radius_positive a q)]
  exact Rge _ _

theorem thickness_bound (n : 0<N) : Multiplier N (upper N) 1 (fun _ δ => (δ:ℂ)) :=
  ⟨fun _ _ => continuous_const,fun _ _ r => (path_control (inside_pos n r)).mono r.2 le_rfl,
    (rpow_pos_of_pos n _).le,le_rfl⟩

end

/-! ## Exact mass equation with a Fourier error datum in the physical moving norm -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open MovingDensity
variable {x y K : ℝ} {w : ℂ} {P : Split}
variable {m δ : ℝ} {D : ℝ → Split} {X : ℝ → ℝ}
variable {G : ℝ → ℝ → ℝ → ℂ} {L : ℝ} {ℓ : ℕ}

def massError (N : ℝ) (D : ℝ → Split) (d : ℝ → ℝ) (l : ℝ) :=
  product (ratio (upper N)) (primitive d l (scaledMass N D))

def massPrice (J k : ℕ) (N B : ℝ) (c : ℕ → ℝ) (K : ℝ) :=
  cost J k N B c (massCost J k N B c K*N^(24/100:ℝ)) 16

theorem Lines.mass_price (h : Lines D (fun η => K*high N (envelope k N) η))
    (p : 0≤K) (b : Thin N w) (n : 2≤N) (r : k+55≤J)
    (v : Parameters.Control J N B c d l) (a : 2≤k) :
    Swept d l (massError N D d l) (massPrice J k N B c K) (envelope k N) := by
  have i := (h.high_time p b n (by omega) v a 0 0).2.2.2
  have z (ξ q : ℝ) := (h.high_errors p b n r v ξ q).2
  have j : 0≤massCost J k N B c K :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (z 0 0)) (envelope_pos _ _ _)
  exact ((upper_ratio (by linarith : 0<N)).product_slices j i z).base n (by omega) v
    (by omega)

theorem scaled_realize (d : ℝ → ℝ) (N : ℝ) (D : ℝ → Split) (t q : ℝ) :
    realize d (scaledMass N D) t q = (R (upper N) q:ℂ)⁻¹*realize d (totalMass D) t q ∧
    realize d (incoming (scaledMass N D)) t q =
      (R (upper N) q:ℂ)⁻¹*realize d (incoming (totalMass D)) t q := by
  simp only [realize,incoming,scaledMass,div_eq_inv_mul,
    mul_left_comm (frequency _) ((R (upper N) q:ℂ)⁻¹),inverse_scale,and_self]

theorem recover_price (n : 0<N) (v : Parameters.Control J N B c d l) (D : ℝ → Split)
    (t q : ℝ) :
    (R (d t) q:ℂ)*realize d (massError N D d l) t q =
      (R (upper N) q:ℂ)*TimeFourier.inverse
        (fun ξ => primitive d l (scaledMass N D) ξ q) t := by
  have i := Complex.ofReal_ne_zero.mpr (radius_positive ((log_range v n).2.2 t) q).ne'
  rw [massError,product_time,ratio,← mul_assoc,mul_div_cancel₀ _ i]

theorem Lines.exact_mass (h : Lines D (fun η => K*high N (envelope k N) η))
    (p : 0≤K) (b : Thin N w) (n : 2≤N) (r : k+48≤J)
    (v : Parameters.Control J N B c d l) (a : 2≤k) (t q : ℝ) :
    let H := fun s => realize d (totalMass D) s q -
      (R (d s) q:ℂ)*realize d (massError N D d l) s q
    HasDerivAt H (realize d (incoming (totalMass D)) t q - 1/2 * H t) t := by
  have y : 0<N := by linarith
  have e := Complex.ofReal_ne_zero.mpr (radius_positive
    (show 0<upper N from rpow_pos_of_pos y _) q).ne'
  have u := (h.high_time p b n r v a t q).2.1.const_mul (R (upper N) q:ℂ)
  dsimp only
  simp only [recover_price y v,mul_sub]
  simp only [fun s => (scaled_realize d N D s q).1,(scaled_realize d N D t q).2,
    mul_sub,mul_left_comm (R (upper N) q:ℂ) (1/2:ℂ),mul_inv_cancel_left₀ e] at u
  exact u

end

end TimeSynthesis

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeSynthesis.Multiplier.product_slices
#print axioms MigrationGeometry.Carrier.TimeSynthesis.product_time
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Multiplier.action
#print axioms MigrationGeometry.Carrier.TimeSynthesis.upper_ratio
#print axioms MigrationGeometry.Carrier.TimeSynthesis.lower_ratio
#print axioms MigrationGeometry.Carrier.TimeSynthesis.share_bound
#print axioms MigrationGeometry.Carrier.TimeSynthesis.thickness_bound
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Lines.mass_price
#print axioms MigrationGeometry.Carrier.TimeSynthesis.recover_price
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Lines.exact_mass
