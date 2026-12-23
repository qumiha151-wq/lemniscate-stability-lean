import Migration.Carrier.Flattening.FixedDisplacement
import Migration.Carrier.AffineCell.PureJunction

/-! # Joint smoothness of the oriented slope through reciprocal time zero -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Flattening

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  AffineCell Smoothing RestartDuhamel.GeometricRate
variable {r t P D a b x y s : ℝ} {f : ℝ → ℝ} {θ ψ u v : ℝ → ℝ → ℝ}
  {j k : ℕ} {n : ℤ} {M L : ℤ → ℝ}

variable (A : Run P)
variable {z : ℂ} {g : ℝ → ℝ}

/-- Keep the coefficient field fixed and put all the time weight on
one spatial derivative in each term of the phase equation. -/
def act (f g : ℝ → ℝ) (x : ℝ) :=
  -iteratedDeriv 4 g x - (5/2)*(iteratedDeriv 1 f x)^2 * iteratedDeriv 2 g x +
  iteratedDeriv 1 g x * (integralStress f x - AngleRecovery.average (integralStress f))

theorem stress_pin (f : ℝ → ℝ) :
    AngleRecovery.stress (pin f) = AngleRecovery.stress f := by
  funext x
  simp only [AngleRecovery.stress,pin_jet f 1,pin_jet f 0]

theorem flux_pin (f : ℝ → ℝ) : integralStress (pin f) = integralStress f := by
  funext x
  rw [integralStress,stress_pin]
  rfl

theorem act_scale (c : ContDiff ℝ ∞ f) (a x : ℝ) :
    act (pin f) (fun x => a * pin f x) x = a * AngleRecovery.phaseRate f x := by
  have d (k : ℕ) : iteratedDeriv (k+1) (fun x => a * pin f x) x =
      a * iteratedDeriv (k+1) f x := by
    have s : ContDiff ℝ ∞ (pin f) := c.sub contDiff_const
    rw [iteratedDeriv_const_mul _ ((s.of_le (by exact_mod_cast le_top)).contDiffAt),pin_jet]
  rw [act,d 3,d 1,d 0,pin_jet f 0,flux_pin,AngleRecovery.phaseRate]
  ring

theorem act_zero (f : ℝ → ℝ) (x : ℝ) : act f (fun _ => 0) x = 0 := by
  simp [act]

theorem act_rows (d : Rows a b j u) (w : Rows a b j v) :
    Rows a b j (fun t => act (u t) (v t)) :=
  ((row_neg (row_jet w 4)).sub
    (((Rows.const (5/2:ℝ)).mul ((row_jet d 1).pow 2)).mul (row_jet w 2))).add
    ((row_jet w 1).mul ((row_flux d).sub (row_average (row_flux d))))

def profileRate (k : ℕ) (s x : ℝ) :=
  -(k:ℝ) * profile A (k+1) s x - diffusion A s *
    pin (act (profile A 0 s) (profile A (k+2) s)) x

theorem change_rows (d : ∀ k, Rows a b j (profile A k)) (k : ℕ) :
    Rows a b j (profileRate A k) := by
  have w := act_rows (d 0) (d (k+2))
  exact ((Rows.const (-(k:ℝ))).mul (d (k+1))).sub
    ((diffusion_rows A (d 0)).mul (w.sub (w.at_point 0)))

theorem inv_weight (i : 0 < s) (k : ℕ) :
    HasDerivAt (fun u : ℝ => (u⁻¹)^k) (-(k:ℝ) * (s⁻¹)^(k+1)) s := by
  apply ((hasDerivAt_inv i.ne').pow k).congr_deriv
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one,← inv_pow]
    ring

end

/-! ## The weighted angle and the oriented slope are jointly smooth through infinity -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  AffineCell Smoothing RestartDuhamel.GeometricRate
variable {r t P D a b x y s : ℝ} {f : ℝ → ℝ} {θ ψ u v : ℝ → ℝ → ℝ}
  {j k : ℕ} {n : ℤ} {M L : ℤ → ℝ}

variable (A : Run P)
variable {z : ℂ} {g : ℝ → ℝ}

theorem change_pos (i : 0 < s) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun u => profile A k u x) (profileRate A k s x) s := by
  have p := inv_pos.mpr i
  have d := ((A.angle_rate p x).sub (A.angle_rate p 0)).comp s (hasDerivAt_inv i.ne')
  have e := (inv_weight i k).mul d
  apply HasDerivAt.congr_of_eventuallyEq (e.congr_deriv _)
  · filter_upwards [lt_mem_nhds i] with v j
    rw [pos_eq A j]
    rfl
  rw [profileRate,frame A i,pos_eq A i (k+1),pos_eq A i (k+2),diffusion_eq A i,
    show ∀ f g, pin (act f g) x = act f g x - act f g 0 from fun _ _ => rfl,
    act_scale (A.regular _),act_scale (A.regular _)]
  simp only [pin,Function.comp_apply,Pi.sub_apply]
  ring

theorem change_neg (i : s < 0) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun u => profile A k u x) (profileRate A k s x) s := by
  have r : profileRate A k s x = 0 := by
    simp only [profileRate,pin,neg_eq A i.le,act_zero,sub_self,mul_zero]
  rw [r]
  apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds i] with v j
  rw [neg_eq A j.le]

theorem initial_rows (a b : ℝ) (k : ℕ) : Rows a b 0 (profile A k) :=
  start_rows fun _ _ _ _ => profile_space A k _ _ _

theorem change_all (s : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun u => profile A k u x) (profileRate A k s x) s := by
  have h := (orders_of_rows (fun a b => change_rows A (initial_rows A a b) k) 0).cont
  have c : Continuous (fun u : ℝ => (u,x)) := continuous_id.prodMk continuous_const
  apply close_time ((profile_space A k 0).cont.comp c) (h.comp c) _ s
  intro u p
  rcases p.lt_or_gt with l|l
  · exact change_neg A l k x
  exact change_pos A l k x

theorem profile_rows (a b : ℝ) (j k : ℕ) : Rows a b j (profile A k) := by
  induction j generalizing k with
  | zero => exact initial_rows A a b k
  | succ j ih =>
    exact (ih k).gain (change_rows A ih k) (fun s _ => change_all A s k)

theorem joint (k : ℕ) : ContDiff ℝ ∞ (Function.uncurry (profile A k)) :=
  contDiff_iff_contDiffAt.mpr fun p =>
    Rows.finish (fun j => profile_rows A (p.1-1) (p.1+1) j k)
      ⟨sub_one_lt _,lt_add_one _⟩ p.2

/-- The oriented slope has a smooth extension
on the entire reciprocal time axis. -/
theorem joint_vector : ContDiff ℝ ∞ (Function.uncurry (vector A)) :=
  contDiff_iff_contDiffAt.mpr fun p =>
    Rows.finish (fun j => vector_rows A (profile_rows A (p.1-1) (p.1+1) j 0))
      ⟨sub_one_lt _,lt_add_one _⟩ p.2

end

end Flattening

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Flattening.act_scale
#print axioms MigrationGeometry.Carrier.Flattening.change_rows
#print axioms MigrationGeometry.Carrier.Flattening.inv_weight
#print axioms MigrationGeometry.Carrier.Flattening.change_all
#print axioms MigrationGeometry.Carrier.Flattening.joint
#print axioms MigrationGeometry.Carrier.Flattening.joint_vector
