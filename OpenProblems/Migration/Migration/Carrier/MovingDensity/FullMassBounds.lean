import Migration.Carrier.MovingDensity.NormalizedSymbol
import Migration.Carrier.Correction.CorrectionRadius

/-! # Keep the applied mass datum in all derivative estimates for the flux -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingDensity

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}
variable {a b : ℝ} {g₁ g₂ : ℝ → ℂ}
variable {D : Split}

theorem Control.scale (h : Control g₁ N A) (c : ℂ) :
    Control (fun t => c*g₁ t) (‖c‖*N) A := by
  simpa only [zero_add] using (Control.const c (le_refl 0)).mul h

theorem Control.small (h : Control g₁ N A) {c : ℂ} (e : ‖c‖≤1) :
    Control (fun t => c*g₁ t) N A :=
  (h.scale c).mono (mul_le_of_le_one_left h.pos e) le_rfl

theorem Control.sub (h : Control g₁ N A) (k : Control g₂ K A) :
    Control (fun t => g₁ t-g₂ t) (N+K) A := by
  simpa only [sub_eq_add_neg,neg_one_mul] using
    h.add (k.small (show ‖(-1:ℂ)‖≤1 by simp))

theorem Control.widen (h : Control g₁ N A) (e : 0≤B) :
    Control g₁ N (A+B) := h.mono le_rfl (le_add_of_nonneg_right e)

theorem Control.double (h : Control g₁ N A) : Control (fun t => 2*g₁ t) (2*N) A := by
  simpa only [show ‖(2:ℂ)‖=(2:ℝ) by norm_num] using h.scale 2

theorem rayR_inv (p : 0<d) (x : ℝ) :
    Control (fun t => (rayR d x t)⁻¹) (R d x)⁻¹ 16 :=
  reciprocal_control (abs_nonneg _) p

theorem path_control (p : 0<d) : Control (path d) d 1 := by
  simpa only [show factor 0 d = path d by funext t; simp [factor,path],zero_add] using factor_control (a:=0) le_rfl p.le

theorem rayR_ne (p : 0<d) (x t : ℝ) : rayR d x t ≠ 0 :=
  factor_pos (abs_nonneg _) p t

def movingMass (d x t : ℝ) := (si x)^2 + path d t*path d t*(co x)^2

theorem movingMass_eq (d x t : ℝ) : movingMass d x t = wm (d*exp t) x := by
  rw [movingMass,←sq,path,wm]
  simpa only [sq] using angular_weight ((↑(d*exp t)):ℂ) x

theorem movingMass_control (p : 0<d) (x : ℝ) :
    Control (movingMass d x) (R d x^2) 2 := by
  have l := ((path_control p).mul (path_control p)).small
    (show ‖co x^2‖≤1 by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (cos_norm x))
  rw [one_add_one_eq_two] at l
  have u := (Control.const ((si x)^2) (by norm_num : (0:ℝ)≤2)).add l
  unfold movingMass
  simp only [mul_comm _ (co x ^ 2)]
  apply u.mono _ le_rfl
  rw [norm_pow,si,Complex.norm_real,Real.norm_eq_abs,R]
  nlinarith [abs_nonneg (sin x)]

end

/-! ## Full mass including the applied datum, relative to either moving or fixed radius -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}
variable {a b : ℝ} {g₁ g₂ : ℝ → ℂ}
variable {D : Split}

def massField (d : ℝ) (y : ℝ → State) (z : ℝ → Data) (x t : ℝ) : ℂ :=
  movingMass d x t * (y t).val .b x +
    2*(path d t * (co x * (y t).val .z x)) + (z t).val .P x

theorem mass_exact (a : Params d w) (y : ℝ → State) (z : ℝ → Data)
    (e : system d w (y 0)=z 0) (x : ℝ) :
    HasDerivAt ((y 0).val .current) (w*massField d y z x 0) x := by
  apply (di (y 0) x).congr_deriv
  rw [eqP a e,massField,movingMass_eq,path_zero,exp_zero,mul_one]
  ring

theorem Symbol.mass (h : Symbol d μ y N B) (p : 0<d) (m : 0<μ) (x : ℝ)
    (u : Control (fun t => (z t).val .P x) (N*R d x) B) :
    Control (massField d y z x) (4*N*R d x) (B+2) := by
  have b := h.readout p m .b x (by decide) (by decide)
  have v := h.readout p m .z x (by decide) (by decide)
  rw [amplitude] at b
  rw [amplitude,mul_one] at v
  have j := (movingMass_control p x).mul b
  have l := ((path_control p).mul (v.small (cos_norm x))).double
  rw [add_comm (2:ℝ)] at j
  apply ((j.add (l.mono le_rfl (by linarith))).add (u.widen (by norm_num))).mono _ le_rfl
  have r := (Rpos p x).ne'
  have e : R d x^2*(N*(1/R d x))=N*R d x := by field_simp
  rw [e]
  linarith [mul_le_mul_of_nonneg_right (Rge d x) h.pos]

theorem Split.Fits.mass (h : D.Fits d μ N) (a : Params d w)
    (m : 0<μ) (l : μ^2=1+|w.im|) (x : ℝ) :
    Control (massField d (response d w (D.curve d)) (D.curve d) x)
      (4*(loss d*N)*R d x) (inverseRate d+2) := by
  apply (h.symbol a m l).mass a.pos m
  apply (h.control a.pos .P x).mono
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h.1 a.loss_ge) (Rpos a.pos x).le
  unfold inverseRate
  linarith [a.loss_ge]

theorem Split.Fits.mass_scaled (h : D.Fits d μ N) (a : Params d w)
    (m : 0<μ) (l : μ^2=1+|w.im|) (x : ℝ) :
    Control (fun t => massField d (response d w (D.curve d)) (D.curve d) x t /
      rayR d x t) (4*(loss d*N)) (inverseRate d+18) := by
  simp only [div_eq_mul_inv]
  apply ((h.mass a m l x).mul (rayR_inv a.pos x)).mono _ (by linarith)
  rw [mul_inv_cancel_right₀ (Rpos a.pos x).ne']

theorem Split.Fits.mass_fixed (h : D.Fits d μ N) (a : Params d w)
    (m : 0<μ) (l : μ^2=1+|w.im|) (x : ℝ) (b : d≤K) :
    Control (fun t => massField d (response d w (D.curve d)) (D.curve d) x t /
      (R K x:ℂ)) (4*(loss d*N)) (inverseRate d+2) := by
  simp only [div_eq_inv_mul]
  apply ((h.mass a m l x).scale _).mono _ le_rfl
  have r := Rpos (a.pos.trans_le b) x
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r,inv_mul_le_iff₀ r,mul_comm (R K x)]
  have z := mul_nonneg (zero_le_one.trans a.loss_ge) h.1
  exact mul_le_mul_of_nonneg_left (add_le_add_right b _) (by positivity)

end

/-! ## Fixed upper radius and the remaining high-frequency power after logarithmic losses -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}
variable {a b : ℝ} {g₁ g₂ : ℝ → ℂ}
variable {D : Split}

theorem ratio_bound (p : 0<d) (r : d≤K) (x : ℝ) :
    R K x / R d x ≤ K/d := by
  rw [div_le_div_iff₀ (Rpos p x) p,R,R]
  linarith [mul_le_mul_of_nonneg_left r (abs_nonneg (sin x))]

theorem radius_multiplier (p : 0<d) (r : d≤K) (x : ℝ) :
    Control (fun t => (R K x:ℂ)/rayR d x t) (K/d) 16 := by
  simp only [div_eq_mul_inv]
  apply ((rayR_inv p x).scale _).mono _ le_rfl
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Rpos (p.trans_le r) x),←div_eq_mul_inv]
  exact ratio_bound p r x

theorem upper_multiplier (n : 0<N) (s : N^(-(101/100:ℝ))≤d) (r : d≤N^(-(77/100:ℝ))) (x : ℝ) :
    Control (fun t => (R (N^(-(77/100:ℝ))) x:ℂ)/rayR d x t) (N^(24/100:ℝ)) 16 := by
  have v : 0<N^(-(101/100:ℝ)) := rpow_pos_of_pos n _
  apply (radius_multiplier (v.trans_le s) r x).mono _ le_rfl
  apply le_trans (div_le_div_of_nonneg_left (rpow_pos_of_pos n _).le v s)
  rw [←rpow_sub n]
  norm_num

theorem high_gain (n : 1≤N) :
    N^(48/100:ℝ) * N^(24/100:ℝ) / N^(74/100:ℝ) = N^(-(2/100:ℝ)) := by
  have v := zero_lt_one.trans_le n
  rw [←rpow_add v,←rpow_sub v]
  norm_num

theorem high_gain_with_logs {C : ℝ} (c : 0<C) (p : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ ξ : ℝ, N^(74/100:ℝ)≤|ξ| →
      C*Correction.loss p N * (N^(48/100:ℝ)*N^(24/100:ℝ)/(1+|ξ|)) ≤ N^(-(1/100:ℝ)) := by
  have t := Correction.absorb_gap (by norm_num : -(2/100:ℝ)< -(1/100:ℝ)) (inv_pos.mpr c) p
  filter_upwards [eventually_ge_atTop 1,t] with N h v
  intro ξ u
  have n := zero_lt_one.trans_le h
  have f := Correction.loss_pos h p
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (rpow_pos_of_pos n (74/100:ℝ))
      (u.trans (le_add_of_nonneg_left zero_le_one))) (by positivity))
  rw [high_gain h,mul_assoc]
  exact (le_inv_mul_iff₀ c).mp v

end

end MovingDensity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingDensity.movingMass_control
#print axioms MigrationGeometry.Carrier.MovingDensity.mass_exact
#print axioms MigrationGeometry.Carrier.MovingDensity.Split.Fits.mass_scaled
#print axioms MigrationGeometry.Carrier.MovingDensity.Split.Fits.mass_fixed
#print axioms MigrationGeometry.Carrier.MovingDensity.upper_multiplier
#print axioms MigrationGeometry.Carrier.MovingDensity.high_gain_with_logs
