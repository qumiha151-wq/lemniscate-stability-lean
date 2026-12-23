import Migration.Carrier.SlowHeat.PositiveReflection

/-! # Positive thickness on the full line, matching derivatives and a common variation bound -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace SlowHeat

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
open TimeFourier
namespace Band
variable (B : Band) {J k : ℕ}

def mass (D : ℝ) (i : ℕ) := D/B.L * (mode i * B.a i)
def thickJet (J k : ℕ) (e D t : ℝ) :=
  (if k=0 then e else 0) +
    ∑ i ∈ range B.m, B.mass D i * Reflection.jet J k (rate i) t
def thick (J : ℕ) (e D : ℝ) := B.thickJet J 0 e D

theorem mass_nonneg (p : 0≤D) (i : ℕ) : 0≤B.mass D i :=
  mul_nonneg (div_nonneg p B.L_pos.le) (mul_nonneg (mode_pos _).le (B.nonneg i))

theorem total_mass (D : ℝ) : ∑ i ∈ range B.m, B.mass D i = D := by
  simp only [mass,←Finset.mul_sum]
  exact div_mul_cancel₀ _ B.L_pos.ne'

theorem thick_deriv (w : k<J) (e D t : ℝ) :
    HasDerivAt (B.thickJet J k e D) (B.thickJet J (k+1) e D t) t := by
  simp only [thickJet,Nat.succ_ne_zero,if_false,zero_add]
  apply HasDerivAt.const_add
  exact HasDerivAt.fun_sum fun i _ => (Reflection.derivative w (rate i) t).const_mul _

theorem thick_eq (J : ℕ) (e D t : ℝ) :
    B.thick J e D t = e + ∑ i ∈ range B.m, B.mass D i * Reflection.atom J (rate i) t := by
  simp only [thick,thickJet,ite_true,Reflection.atom]

theorem thickness_sum (e D t : ℝ) :
    B.d e D t = e + ∑ i ∈ range B.m, B.mass D i * exp (rate i*t) := by
  rw [B.thickness,mul_sum]
  simp only [mass,amp,mul_assoc]

theorem thick_past (J : ℕ) (e D : ℝ) (u : t≤0) : B.thick J e D t = B.d e D t := by
  simp only [B.thick_eq,B.thickness_sum,Reflection.past_atom _ _ u]

theorem thick_bounds (p : 0≤D) (J : ℕ) (e t : ℝ) :
    B.d e D (-|t|) ≤ B.thick J e D t ∧
      B.thick J e D t - e ≤ cost J 0 * (B.d e D (-|t|)-e) := by
  rw [B.thick_eq,B.thickness_sum,add_sub_cancel_left,add_sub_cancel_left,mul_sum]
  constructor
  · apply add_le_add le_rfl
    apply sum_le_sum
    intro i _
    rw [mul_neg]
    exact mul_le_mul_of_nonneg_left (Reflection.lower _ (rate_nonneg _) _) (B.mass_nonneg p _)
  · apply sum_le_sum
    intro i _
    rw [mul_neg,mul_left_comm (cost _ _)]
    exact mul_le_mul_of_nonneg_left (Reflection.atom_bounds _ (rate_nonneg _) _).2
      (B.mass_nonneg p _)

theorem thick_range (p : 0≤D) (J : ℕ) (e t : ℝ) :
    e ≤ B.thick J e D t ∧ B.thick J e D t ≤ e + cost J 0 * D := by
  obtain ⟨u,v⟩ := B.thick_bounds p J e t
  refine ⟨(B.d_lower p _ _).trans u,?_⟩
  have h := mul_le_mul_of_nonneg_left (B.d_upper p e (neg_nonpos.mpr (abs_nonneg t)))
    (zero_le_one.trans (cost_ge J 0))
  linarith

end Band

end

/-! ## One integrable control for all derivatives of the thickness -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
open TimeFourier
namespace Band
variable (B : Band) {J k : ℕ}

def cap := (2*(B.m:ℝ))^2
def speed (D t : ℝ) :=
  ∑ i ∈ range B.m, B.mass D i * (rate i * exp (rate i*t))

theorem cap_pos : 0<B.cap := by have := B.pos; unfold cap; positivity

theorem d_deriv (e D t : ℝ) : HasDerivAt (B.d e D) (B.speed D t) t := by
  rw [funext (B.thickness_sum e D)]
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum (A:=fun i u => B.mass D i * exp (rate i*u))
  intro i _
  apply (((hasDerivAt_id' t).const_mul (rate i)).exp.const_mul _).congr_deriv
  ring

theorem speed_nonneg (p : 0≤D) (t : ℝ) : 0≤B.speed D t :=
  sum_nonneg fun i _ => mul_nonneg (B.mass_nonneg p i)
    (mul_nonneg (rate_nonneg i) (exp_pos _).le)

theorem speed_bound (p : 0≤D) (e t : ℝ) : B.speed D t ≤ B.cap * (B.d e D t-e) := by
  rw [B.thickness_sum,add_sub_cancel_left,mul_sum,speed]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm B.cap]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (rate_bound hi) (exp_pos _).le) (B.mass_nonneg p _)

theorem thick_control (p : 0≤D) (J k : ℕ) (e t : ℝ) :
    |B.thickJet J (k+1) e D t| ≤ cost J (k+1) * B.cap^k * B.speed D (-|t|) := by
  simp only [thickJet,Nat.succ_ne_zero,if_false,zero_add,speed,mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  have a := B.mass_nonneg p i
  have b := rate_nonneg i
  have c := zero_le_one.trans (cost_ge J (k+1))
  rw [abs_mul,abs_of_nonneg a,mul_neg,mul_left_comm (cost _ _ * _)]
  apply mul_le_mul_of_nonneg_left _ a
  apply (Reflection.jet_bound _ _ b t).trans
  rw [pow_succ,←mul_assoc,←mul_assoc,mul_assoc (cost _ _ * rate i ^ k)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b (rate_bound hi) k) c) (by positivity)

theorem thick_relative (p : 0≤D) (v : 0≤e) (J k : ℕ) (t : ℝ) :
    |B.thickJet J (k+1) e D t| ≤ cost J (k+1) * B.cap^(k+1) * B.thick J e D t := by
  apply (B.thick_control p J k e t).trans
  rw [pow_succ,←mul_assoc,mul_assoc (cost _ _ * _)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (zero_le_one.trans (cost_ge _ _))
    (pow_nonneg B.cap_pos.le k))
  exact (B.speed_bound p e _).trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ v).trans (B.thick_bounds p _ _ _).1) B.cap_pos.le)

end Band

end

/-! ## Matched derivatives are actual iterated derivatives through the specified order -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
open TimeFourier

theorem Reflection.continuous (h : j ≤ m) (r : ℝ) : Continuous (Reflection.jet m j r) := by
  let g := fun t : ℝ => r^j * exp (r*t)
  have a : Continuous g := by unfold g; fun_prop
  have b : Continuous (reflected m j g) := by
    unfold reflected
    exact continuous_finsetSum _ fun _ _ => continuous_const.mul (a.comp (continuous_const.mul continuous_id))
  apply continuous_if_le continuous_id continuous_const a.continuousOn b.continuousOn
  intro x hx
  change x=0 at hx
  rw [hx,←future h le_rfl,past le_rfl]

theorem sequence_smooth {F : ℕ → ℝ → ℝ} (a : ∀ i, i ≤ m → Continuous (F i))
    (d : ∀ i, i < m → ∀ t, HasDerivAt (F i) (F (i+1) t) t) (e : i+j ≤ m) :
    ContDiff ℝ j (F i) := by
  induction j generalizing i with
  | zero => exact contDiff_zero.mpr (a i e)
  | succ j ih =>
    have h := d i (by omega)
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    exact ⟨fun t => (h t).differentiableAt,by simp,by
      rw [funext fun t => (h t).deriv]
      exact ih (by omega)⟩

theorem sequence_eq {F : ℕ → ℝ → ℝ}
    (d : ∀ i, i < m → ∀ t, HasDerivAt (F i) (F (i+1) t) t) (e : j ≤ m) :
    iteratedDeriv j (F 0) = F j := by
  induction j with
  | zero => rw [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ,ih (by omega)]
    exact funext fun t => (d j e t).deriv

namespace Band
variable (B : Band) {J k : ℕ}

theorem thick_smooth (J : ℕ) (e D : ℝ) : ContDiff ℝ J (B.thick J e D) := by
  apply sequence_smooth (F:=fun i => B.thickJet J i e D) _
    (fun _ h => B.thick_deriv h e D) (by simp : 0+J≤J)
  intro i h
  exact continuous_const.add (continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (Reflection.continuous h _))

theorem thick_jet (h : k≤J) (e D : ℝ) :
    iteratedDeriv k (B.thick J e D) = B.thickJet J k e D :=
  sequence_eq (F:=fun i => B.thickJet J i e D) (fun _ w => B.thick_deriv w e D) h

end Band

end

end SlowHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SlowHeat.Band.thick_past
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.thick_range
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.thick_deriv
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.thick_control
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.thick_relative
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.thick_smooth
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.thick_jet
