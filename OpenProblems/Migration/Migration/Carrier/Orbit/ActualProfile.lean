import Migration.Carrier.Orbit.BoundedTranslation

/-! # A uniform microscopic expansion for the exact moving background -/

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

def center (Y : ℝ → ℝ → ℂ) (N : ℤ) (t x : ℝ) : ℂ :=
  (((N:ℝ)*drift:ℝ):ℂ) * Y (TwoModes.rate N*t) (x/N)

def scaleAt (Y : ℝ → ℝ → ℂ) (N : ℤ) (t x : ℝ) : ℂ :=
  da Y (TwoModes.rate N*t) (x/N)

def pose (Y : ℝ → ℝ → ℂ) (N : ℤ) (t x : ℝ) : ℂ :=
  center Y N t x + Modulation.P x * scaleAt Y N t x

theorem scale_eq (Y : ℝ → ℝ → ℂ) (N : ℤ) (t x : ℝ) :
    scaleAt Y N t x = (sample Y (point N t x)).z := by
  rw [scaleAt,div_eq_inv_mul]
  rfl

theorem pose_eq (Y : ℝ → ℝ → ℂ) (N : ℤ) (t x : ℝ) :
    track Y (N:ℝ)⁻¹ t x - pose Y N t x =
      -(((N:ℝ)⁻¹:ℝ):ℂ) * Modulation.Q x * (sample Y (point N t x)).a := by
  rw [pose,scale_eq,center,track,motion,placed,div_eq_inv_mul x,Complex.ofReal_mul,
    Complex.ofReal_inv,div_inv_eq_mul,mul_comm (drift:ℂ)]
  change _ + _ - _ - (_ + _) = _ * _ * da (da Y) (slowTime (N:ℝ)⁻¹ t) ((N:ℝ)⁻¹*x)
  erw [neg_mul,neg_mul,sub_right_comm,sub_self,zero_sub]

include S d
theorem pose_close : ‖track Y (N:ℝ)⁻¹ τ x - pose Y N τ x‖ ≤ K^2*(N:ℝ)⁻¹ := by
  have n := S.positive
  have s := d.slow _ (in_region S x τ) (show (N:ℝ)⁻¹ ≠ 0 by positivity)
  rw [pose_eq,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    mul_assoc,mul_comm,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (d.fast x).2 s.2.1 (norm_nonneg _) d.pos.le)
    (by positivity)

theorem pose_size : ‖pose Y N τ x - center Y N τ x‖ ≤ K^2 := by
  have n := S.positive
  have s := d.slow _ (in_region S x τ) (show (N:ℝ)⁻¹ ≠ 0 by positivity)
  rw [pose,add_sub_cancel_left,scale_eq,norm_mul,sq]
  exact mul_le_mul (d.fast x).1 s.1 (norm_nonneg _) d.pos.le

theorem tangent_close :
    ‖deriv (track Y (N:ℝ)⁻¹ τ) x - scaleAt Y N τ x * T x‖ ≤ K*(N:ℝ)⁻¹^2 := by
  have n := S.positive
  have s := d.slow _ (in_region S x τ) (show (N:ℝ)⁻¹ ≠ 0 by positivity)
  rw [D.control.base.tangent (by positivity) (S.range τ.property),scale_eq,← sub_mul,
    norm_mul,T_norm,mul_one]
  change ‖(sample Y (point N τ x)).value (N:ℝ)⁻¹ - _‖ ≤ _
  rw [Scale.value,add_sub_cancel_left,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right s.2.2 (by positivity)

end

/-! ## The five-field estimate controls the derivative of the actual displacement -/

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

include H p in
theorem shift_speed (k : Bool) (v : (τ:ℝ) ∈ Ioo a b) :
    ‖deriv (shift S (P k) τ) x‖ ≤ E*M*(N:ℝ)⁻¹ := by
  have b₀ := (each_weak k (H.operation p 0)).point (τ,x)
  have w : frame (shift S (P k) τ) x = (trace S P k (τ,x)).1 :=
    congrArg Prod.fst (actual_trace S P k τ x v)
  rw [frame_rep,Pi.mul_apply,norm_mul,T_norm,mul_one,w,mul_assoc E]
  exact b₀

include H p d in
theorem actual_speed (k : Bool) (v : (τ:ℝ) ∈ Ioo a b) :
    ‖deriv ((track Y (N:ℝ)⁻¹ + shift S (P k)) τ) x - scaleAt Y N τ x*T x‖ ≤
      (K+E*M)*(N:ℝ)⁻¹ := by
  have n := S.positive
  have u := ((track_motion S).space _ v).differentiable (by decide)
  have w := ((shift_motion S (P k)).space _ v).differentiable (by decide)
  rw [Pi.add_apply,deriv_add (u x) (w x),add_sub_right_comm,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((tangent_close S τ x d).trans ?_)
    (shift_speed S τ x H p k v))
  exact mul_le_mul_of_nonneg_left (sq_le (by positivity) (unit_e n)) d.pos.le

include p in
theorem cap_base : Cap N j (P false) (M*(N:ℝ)⁻¹^2) :=
  p.base.enlarge (le_of_eq (by ring))

include p S h in
theorem translation_size :
    ‖(solution S (P false)).U τ x‖ ≤ 2*(C*(duration A B*M)) := by
  rw [Response.U,horizontal_at]
  exact uniform_plane S τ x (cap_base p) (slow_mass S (cap_base p)) h (by decide)

include h l p S in
theorem translation_slope :
    ‖deriv ((solution S (P false)).U τ) x‖ ≤ 2*cost C L*M*(N:ℝ)⁻¹ := by
  let W := solution S (P false)
  have n := S.positive
  rw [Response.U,derivative W.le W.plane (by decide),horizontal_at]
  refine (slope_bounds S τ x (cap_base p) h l).1.trans ?_
  exact le_of_eq (by field_simp)

end

/-! ## The microscopic expansion with absolute position retained even after the slow time interval -/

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

def margin (K C L M : ℝ) := K^2 + slopeCost K C L*M

include S d h l p in
theorem actual_position :
    let U := (solution S (P false)).U
    ‖(track Y (N:ℝ)⁻¹ + shift S (P false)) τ x - (pose Y N τ x + U τ x)‖ ≤
      margin K C L M*(N:ℝ)⁻¹ := by
  intro U
  have n := S.positive
  have z := shift_remainder S τ x (cap_base p) h l d
  rw [show (N:ℝ)*(M*(N:ℝ)⁻¹^2) = M*(N:ℝ)⁻¹ by field_simp,← mul_assoc] at z
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,margin,add_mul]
  refine (norm_add_le _ _).trans (add_le_add (pose_close S τ x d) ?_)
  unfold U
  rw [Response.U,horizontal_at]
  exact z

def spanCost (K C L M A B : ℝ) := margin K C L M + (K^2 + 2*(C*(duration A B*M)))

include h l d in
theorem spanCost_nn (m : 0 ≤ M) : 0 ≤ spanCost K C L M A B := by
  have w := slopeCost_nn d.pos.le h l
  have g := duration_nn D.lt.le
  unfold spanCost margin
  positivity

include S d h l p in
theorem actual_window (m : 0 ≤ M) :
    ‖(track Y (N:ℝ)⁻¹ + shift S (P false)) τ x - center Y N τ x‖ ≤ spanCost K C L M A B := by
  have w := actual_position S τ x h l d p
  have k : 0 ≤ margin K C L M :=
    add_nonneg (sq_nonneg _) (mul_nonneg (slopeCost_nn d.pos.le h l) m)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (w.trans (mul_le_of_le_one_right k (unit_e S.positive))) ?_)
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans
    (add_le_add (pose_size S τ x d) (translation_size S τ x h p))

end

end Orbit

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orbit.pose_close
#print axioms MigrationGeometry.Carrier.Orbit.tangent_close
#print axioms MigrationGeometry.Carrier.Orbit.shift_speed
#print axioms MigrationGeometry.Carrier.Orbit.actual_speed
#print axioms MigrationGeometry.Carrier.Orbit.translation_size
#print axioms MigrationGeometry.Carrier.Orbit.translation_slope
#print axioms MigrationGeometry.Carrier.Orbit.actual_position
#print axioms MigrationGeometry.Carrier.Orbit.actual_window
