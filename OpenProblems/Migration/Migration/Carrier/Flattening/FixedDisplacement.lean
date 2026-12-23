import Migration.Carrier.Flattening.InvertedProfile
import Migration.Carrier.AffineCell.PlaneMotion

/-! # Recover both the speed and the oriented tangent from one relative angle -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Flattening
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  AffineCell Smoothing RestartDuhamel.GeometricRate
variable {r t P D a b x y s : ℝ} {f : ℝ → ℝ} {θ ψ u v : ℝ → ℝ → ℝ}
  {j k : ℕ} {n : ℤ} {M L : ℤ → ℝ}

variable (A : Run P)
variable {z : ℂ} {g : ℝ → ℝ}

/-- Displacement at unit speed, in the frame at the marked point. -/
def resultant (f : ℝ → ℝ) := ∫ x in (0:ℝ)..period, direction (f x)

theorem resultant_zero : resultant (fun _ => 0) = (period : ℂ) := by
  simp [resultant,direction,intervalIntegral.integral_const,Complex.real_smul]

theorem turn_origin (t x : ℝ) :
    A.field t 0 * direction (pin (A.angle t) x) = A.field t x := by
  simp only [Run.field,pin,Complex.real_smul,direction,mul_assoc,← Complex.exp_add,
    ← add_mul,← Complex.ofReal_add,add_sub_cancel]

theorem product (i : 0 ≤ t) :
    A.field t 0 * resultant (pin (A.angle t)) = (P:ℂ) := by
  have w : chord (A.speed t) (A.angle t) = (P:ℂ) :=
    (conserved (A.valid (A.time t)) ⟨(native A i).1,le_rfl⟩).trans A.basin.fixed
  rw [resultant,← intervalIntegral.integral_const_mul]
  apply Eq.trans _ w
  exact intervalIntegral.integral_congr fun x _ => turn_origin A t x

def base (s : ℝ) := resultant (profile A 0 s)
def diffusion (s : ℝ) := (‖base A s‖ / P)^4
def vector (s x : ℝ) := (P:ℂ) * direction (profile A 0 s x) / base A s

theorem frame (i : 0 < s) : profile A 0 s = pin (A.angle s⁻¹) := by
  simp only [pos_eq A i,pow_zero,one_mul]

theorem balance (i : 0 < s) : A.field s⁻¹ 0 * base A s = (P:ℂ) := by
  rw [base,frame A i]
  exact product A (inv_pos.mpr i).le

theorem base_ne (s : ℝ) : base A s ≠ 0 := by
  rcases lt_or_ge 0 s with i|i
  · intro l
    have b := balance A i
    rw [l,mul_zero] at b
    exact (Complex.ofReal_ne_zero.mpr A.basin.pos.ne') b.symm
  rw [base,neg_eq A i,resultant_zero]
  exact Complex.ofReal_ne_zero.mpr PhysicalModes.period_pos.ne'

theorem diffusion_eq (i : 0 < s) : diffusion A s = (A.speed s⁻¹ ^ 4)⁻¹ := by
  have w := congrArg norm (balance A i)
  rw [norm_mul,A.field_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos A.basin.pos] at w
  have y : ‖base A s‖ / P = (A.speed s⁻¹)⁻¹ := by
    apply (div_eq_iff A.basin.pos.ne').mpr
    have m := congrArg ((A.speed s⁻¹)⁻¹ * ·) w
    rwa [inv_mul_cancel_left₀ (A.pos _).ne'] at m
  rw [diffusion,y,inv_pow]

theorem vector_eq (i : 0 < s) (x : ℝ) : vector A s x = A.field s⁻¹ x := by
  rw [vector,frame A i,div_eq_iff (base_ne A _),← balance A i,mul_right_comm,turn_origin]

theorem vector_end (i : s ≤ 0) (x : ℝ) : vector A s x = ((P / period : ℝ) : ℂ) := by
  simp only [vector,base,neg_eq A i,resultant_zero,direction,Complex.ofReal_zero,
    zero_mul,Complex.exp_zero,mul_one,Complex.ofReal_div]

theorem base_rows (h : Rows a b j (profile A 0)) :
    Rows a b j (fun s _ => base A s) :=
  (row_direction h).integral.at_point period

theorem diffusion_rows (h : Rows a b j (profile A 0)) :
    Rows a b j (fun s _ => diffusion A s) :=
  (((base_rows A h).map norm (fun _ _ _ => contDiffAt_id.norm ℝ (base_ne A _))).div_const P).pow 4

theorem vector_rows (h : Rows a b j (profile A 0)) : Rows a b j (vector A) :=
  ((row_direction h).pair (base_rows A h)).map (fun p => (P:ℂ)*p.1/p.2)
    fun t _ x => by
      simp only [div_eq_mul_inv]
      exact (contDiffAt_const.mul contDiffAt_fst).mul
        ((contDiffAt_snd (p:=(direction (profile A 0 t x),base A t))).inv (base_ne A t))

end Flattening

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Flattening.balance
#print axioms MigrationGeometry.Carrier.Flattening.diffusion_eq
#print axioms MigrationGeometry.Carrier.Flattening.vector_eq
#print axioms MigrationGeometry.Carrier.Flattening.vector_rows
