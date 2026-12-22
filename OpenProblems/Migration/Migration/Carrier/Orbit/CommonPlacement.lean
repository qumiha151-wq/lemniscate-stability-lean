import Migration.Carrier.Orbit.ActualProfile

/-! # A common bounded physical translation in the coupled solve -/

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

variable {G : ℝ} (w : Cap N j g G)

theorem solution_jets (f : Field a b) {r : ℕ} (m : r ≤ 4) :
    OrderSum (bandSize N) j (jets N r (solution S f).y) := by
  have u := coeff_sum N j f
  have t := (order_map (long_weight N).nn (incl a b) u).1
  change OrderSum _ _ (jets N r (S.right.sup.y (coeff N j f)))
  rw [(S.right.proof.common u).1]
  exact ((S.right.proof.peak t).1 r m).1

include u w

theorem solution_sub : (solution S (f-g)).y = (solution S f).y - (solution S g).y ∧
    (solution S (f-g)).p = (solution S f).p - (solution S g).p := by
  have t := S.right.proof.linear₁ (coeff_sum N j g) (coeff_sum N j f) (-1)
  have neg {E : Type} [AddCommGroup E] [Module ℂ E] (x y : E) :
      (-1:ℂ) • x + y = y - x := by rw [neg_smul,one_smul,neg_add_eq_sub]
  erw [neg (coeff N j g) (coeff N j f),neg (S.right.sup.y _) (S.right.sup.y _),
    neg (S.right.sup.U _) (S.right.sup.U _)] at t
  change S.right.sup.y (coeff N j (f-g)) = _ ∧ S.right.sup.U (coeff N j (f-g)) = _
  rw [coeff_sub S.positive u w]
  exact ⟨t.1,t.2.2.1⟩

theorem planar_sub {r : ℕ} (m : r ≤ 4) :
    planeJet N r (solution S (f-g)).y τ x =
      planeJet N r (solution S f).y τ x - planeJet N r (solution S g).y τ x := by
  have e (y z : Macro.Slot → Paths a b) : jets N r (y-z) = jets N r y - jets N r z := by
    funext i
    simp only [jets,Pi.sub_apply,smul_sub]
  rw [(solution_sub S u w).1,planeJet,e,
    plane_sub τ x (solution_jets S f m) (solution_jets S g m),cart_sub]
  rfl

omit u w in
theorem v_value (F : Field a b) :
    ((solution S F).V τ).v x = (view N (solution S F).p (τ,x)).re := by
  have r (p : ℤ → Paths a b) : scalarTerm N 0 p = p := by
    funext i
    simp [scalarTerm]
  simp only [Response.V,micro,Reconstruction.height,signal_eq,r,view]

theorem normal_sub :
    ((solution S (f-g)).V τ).v x = ((solution S f).V τ).v x - ((solution S g).V τ).v x := by
  simp only [v_value S τ x,(solution_sub S u w).2,
    view_sub (solution S f).normal.continuous (solution S g).normal.continuous,
    Pi.sub_apply,Complex.sub_re]

theorem shift_sub :
    shift S (f-g) τ x = shift S f τ x - shift S g τ x := by
  simp only [physical_lift S τ x,planar_sub S τ x u w (r:=0) (by decide),
    planar_sub S τ x u w (r:=1) (by decide),planar_sub S τ x u w (r:=2) (by decide),
    normal_sub S τ x u w,Complex.ofReal_sub,placedJet,mul_sub]
  abel

end

/-! ## An integrated error alone controls the full displacement in the uniform norm -/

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

variable {G : ℝ} (w : Cap N j g G)

variable (e : 0 ≤ J)

include u v e in
theorem vertical_peak :
    ‖(((solution S f).V τ).v x : ℂ)‖ ≤ J*W := by
  have a₁ := coeff_sum N j f
  have t := (order_map (long_weight N).nn (incl a b) a₁).1
  have z := (S.right.proof.peak t).2
  have b := mass_coeff S.positive u v
  rw [v_value,Complex.norm_real,Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans
    ((value_bound τ x (solution S f).normal.continuous).trans ?_)
  change orderNorm _ _ (S.right.sup.U (coeff N j f)) ≤ _
  rw [(S.right.proof.common a₁).2.2.1]
  exact z.trans (mul_le_mul_of_nonneg_left b e)

def peakCost (K C J : ℝ) := (K/drift*4*C + K*J) + 2*C

theorem peakCost_nn (k : 0 ≤ K) (c : 0 ≤ C) (z : 0 ≤ J) : 0 ≤ peakCost K C J := by
  have := drift_pos
  unfold peakCost
  positivity

include u v e h d in
theorem shift_peak : ‖shift S f τ x‖ ≤ peakCost K C J*W := by
  have n := S.positive
  have z := (d.slow _ (in_region S x τ) (show (N:ℝ)⁻¹ ≠ 0 by positivity)).1
  have y := d.fast x
  have p (r : ℕ) := uniform_plane (r:=r) S τ x u v h
  have g : ‖Carrier.N x * (((solution S f).V τ).v x : ℂ)‖ ≤ J*W := by
    rw [norm_mul,N_norm,one_mul]
    exact vertical_peak S τ x u v e
  rw [physical_lift S τ x]
  refine (norm_le_norm_sub_add _ (planeJet N 0 (solution S f).y τ x)).trans
    ((add_le_add (placedJet_cost y.1 y.2 z (p 1 (by decide)) (p 2 (by decide)) g)
      (p 0 (by decide))).trans ?_)
  exact le_of_eq (by unfold peakCost; ring)

include p h d e in
theorem change_size :
    ‖shift S (P true) τ x - shift S (P false) τ x‖ ≤ peakCost K C J*M*(N:ℝ)⁻¹ := by
  have n := S.positive
  have a : Mass N j (P true - P false) (M*(N:ℝ)⁻¹) := by
    have t := p.change
    rw [mul_inv_cancel₀ (by positivity : (N:ℝ) ≠ 0),one_mul] at t
    exact t
  rw [← shift_sub S τ x p.total p.base,mul_assoc]
  exact shift_peak S τ x (p.total.sub p.base) a h d e

end

/-! ## A common translation and uniform errors for both solutions with arbitrary added layers -/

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

variable {G : ℝ} (w : Cap N j g G)

include p h d in
theorem each_change (e : 0 ≤ J) (m : 0 ≤ M) (k : Bool) :
    ‖shift S (P k) τ x - shift S (P false) τ x‖ ≤ peakCost K C J*M*(N:ℝ)⁻¹ := by
  cases k
  · rw [sub_self,norm_zero]
    have n := S.positive
    have := peakCost_nn d.pos.le h e
    positivity
  exact change_size S τ x h d p e

def twinMargin (K C L J M : ℝ) := peakCost K C J*M + margin K C L M

include p h l d in
theorem paired_position (e : 0 ≤ J) (m : 0 ≤ M) (k : Bool) (V : ℝ → ℝ → ℂ) :
    let U := (solution S (P false)).U
    ‖curve S V (P k) τ x - (pose Y N τ x + V τ x + U τ x)‖ ≤
      twinMargin K C L J M*(N:ℝ)⁻¹ := by
  intro U
  have a := actual_position S τ x h l d p
  have b := each_change S τ x h d p e m k
  rw [twinMargin,add_mul]
  refine le_trans ?_ ((norm_add_le _ _).trans (add_le_add b a))
  apply le_of_eq
  congr 1
  simp only [curve,Pi.add_apply,U]
  abel

include p h l d in
theorem paired_window (e : 0 ≤ J) (m : 0 ≤ M) (k : Bool) (V : ℝ → ℝ → ℂ)
    (r : ‖V τ x‖ ≤ G) :
    ‖curve S V (P k) τ x - center Y N τ x‖ ≤
      G + (peakCost K C J*M + spanCost K C L M A B) := by
  have a := actual_window S τ x h l d p m
  have b := (each_change S τ x h d p e m k).trans (mul_le_of_le_one_right
    (mul_nonneg (peakCost_nn d.pos.le h e) m) (unit_e S.positive))
  refine le_trans ?_ ((norm_add_le _ _).trans
    (add_le_add r ((norm_add_le _ _).trans (add_le_add b a))))
  apply le_of_eq
  congr 1
  simp only [curve,Pi.add_apply]
  abel

include p H d in
theorem paired_slope (k : Bool) {V : ℝ → ℝ → ℂ} (r : Motion N a b V)
    (z : (τ:ℝ) ∈ Ioo a b) :
    ‖deriv (curve S V (P k) τ) x - (scaleAt Y N τ x*T x + deriv (V τ) x)‖ ≤
      (K+E*M)*(N:ℝ)⁻¹ := by
  have da := (((track_motion S).add (shift_motion S (P k))).space _ z).differentiable (by decide)
  have db := (r.space _ z).differentiable (by decide)
  rw [curve,add_right_comm,Pi.add_apply,deriv_add (da x) (db x),add_sub_add_right_eq_sub]
  exact actual_speed S τ x d H p k z

end

end Orbit

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orbit.solution_sub
#print axioms MigrationGeometry.Carrier.Orbit.shift_sub
#print axioms MigrationGeometry.Carrier.Orbit.vertical_peak
#print axioms MigrationGeometry.Carrier.Orbit.shift_peak
#print axioms MigrationGeometry.Carrier.Orbit.change_size
#print axioms MigrationGeometry.Carrier.Orbit.paired_position
#print axioms MigrationGeometry.Carrier.Orbit.paired_window
#print axioms MigrationGeometry.Carrier.Orbit.paired_slope
