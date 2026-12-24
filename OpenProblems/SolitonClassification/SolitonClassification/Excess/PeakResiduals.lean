import SolitonClassification.Excess.HarmonicRates

/-! # First-order corrections with sharper control on the position -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {φ : ℝ → ℝ}

/-- Polynomial numerators after removing the rapidly oscillating terms.
The two powers of r in the denominators differ by one. -/
def first (u p : ℂ) := u/γ*p
def remU (u l w v h p : ℂ) :=
  first (moveE u l w v - v*u) p + h*first u (w-γ)
def remV (u l w v h q r g : ℂ) :=
  dRhs u l q (moveE u l w v) (r*moveL u w r g)
    - 2*v*rhs u l q + h*rhs u l (freq2 w)

namespace Dial

def CU (d : Dial) (φ : ℝ → ℝ) (x : ℝ) :=
  (↑(beat d/d.r x):ℂ)*first (d.E x) (P (φ x))
def CV (d : Dial) (φ : ℝ → ℝ) (x : ℝ) :=
  (↑(beat d/d.r x^2):ℂ)*rhs (d.E x) (d.force x) (Q (φ x))
def RU (d : Dial) (φ : ℝ → ℝ) (x : ℝ) :=
  (↑(beat d/d.r x^2):ℂ)*remU (d.E x) (d.force x) (wave (φ x)) (d.dr x) (d.err x) (P (φ x))
def RV (d : Dial) (φ : ℝ → ℝ) (x : ℝ) :=
  (↑(beat d/d.r x^3):ℂ)*remV (d.E x) (d.force x) (wave (φ x)) (d.dr x) (d.err x) (Q (φ x))
    (d.r x) d.z.D

end Dial

namespace Lift
variable (l : Lift d X φ)
include l

theorem adjusted_U (i : x∈Icc 0 X) :
    HasDerivAt (fun t => d.U t-d.CU φ t) (d.V x-d.RU φ x) x := by
  have b := Dial.r_pos (l.active x i)
  have a : HasDerivAt d.r (d.dr x) x := Dial.r_d (l.active x i)
  have c := ((hasDerivAt_const x (beat d)).div a b.ne').ofReal_comp
  have w := ((l.direction_d i).div_const (γ:ℂ)).mul ((P_d _).scomp x (l.clock _ i))
  apply ((l.U_d i).sub (c.mul w)).congr_deriv
  rw [Complex.real_smul]
  simp only [Function.comp_apply,Pi.div_apply,Pi.mul_apply,d.V_factor,Dial.RU,remU,first,
    Dial.err,Dial.slope]
  push_cast
  have r := Complex.ofReal_ne_zero.mpr b.ne'
  have t := Complex.ofReal_ne_zero.mpr (beat_pos d).ne'
  have g := Complex.ofReal_ne_zero.mpr γ_pos.ne'
  field_simp
  ring

theorem adjusted_V (i : x∈Icc 0 X) :
    HasDerivAt (fun t => d.V t-d.CV φ t) (-d.force x-d.RV φ x) x := by
  have b := Dial.r_pos (l.active x i)
  have a : HasDerivAt d.r (d.dr x) x := Dial.r_d (l.active x i)
  have c := ((hasDerivAt_const x (beat d)).div (a.pow 2) (sq_pos_of_pos b).ne').ofReal_comp
  have w := dRhs_at (l.direction_d i) (l.force_d i) ((Q_d _).scomp x (l.clock _ i))
  apply ((l.V_d i).sub (c.mul w)).congr_deriv
  rw [Complex.real_smul]
  simp only [Function.comp_apply,Pi.div_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,
    Dial.RV,remV,Dial.err,Dial.slope,freq2,overtone,dRhs,rhs]
  push_cast
  simp only [map_mul,map_div₀,Complex.conj_ofReal]
  have r := Complex.ofReal_ne_zero.mpr b.ne'
  have t := Complex.ofReal_ne_zero.mpr (beat_pos d).ne'
  field_simp
  ring

end Lift

end

/-! ## A compact set for the four correction numerators -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {φ : ℝ → ℝ}

/-- A uniform bound for the physical load divided by the chosen scale. -/
def forceBound := Profile.universal/D

theorem forceBound_pos : 0<forceBound :=
  div_pos (lt_of_lt_of_le zero_lt_one Profile.universal_large) D_pos

structure Limited (d : Dial) : Prop where
  force : ∀ t, ‖d.force t‖≤forceBound
  gen : ‖d.z.D‖≤Profile.scaleBound

theorem limited (p : Profile) (i : e^2=1) (a : 0<κ) (b : κ≤1) :
    Limited (dial p i a b) := by
  let d := dial p i a b
  refine ⟨?_,p.generator_bound⟩
  intro t
  have l : ‖d.z.Y (d.time t)‖≤Profile.radiusBound := Peak.position p i _
  change ‖d.force t‖≤_
  rw [Dial.force,Dial.U,←mul_div_assoc,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos D_pos,norm_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (show ‖d.z.D‖≤Profile.scaleBound from p.generator_bound)
      l (norm_nonneg _) (zero_le_one.trans Profile.scale_large)) D_pos.le

theorem dr_bound (h : Limited d) (k : d.κ≤d.r t) :
    |d.dr t|≤2*forceBound := by
  have a := Dial.live k
  have f := d.z.F_bound (d.time t)
  rw [←norm_mul,d.load,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos D_pos] at f
  rw [Dial.dr,abs_div,abs_mul,abs_of_pos (mul_pos (by norm_num) omega0_pos),
    div_le_iff₀ (mul_pos (by norm_num) omega0_pos)]
  apply (mul_le_mul (d.z.v_bound a) (f.trans
    (mul_le_mul_of_nonneg_left (h.force _) D_pos.le)) (abs_nonneg _) zero_le_one).trans
  rw [D]
  linarith only [mul_pos forceBound_pos omega0_pos]

theorem Lift.err_bound (l : Lift d X φ) (h : Limited d) (i : t∈Icc 0 X) :
    |d.err t|≤2*forceBound := by
  have a := Dial.r_pos (l.active t i)
  rw [Dial.err,abs_mul,abs_of_pos a]
  apply (mul_le_mul_of_nonneg_left (l.phase_error i) a.le).trans
  field_simp
  linarith only [h.force t,forceBound_pos]

abbrev Values := Fin 9 → ℂ
def coefficients (d : Dial) (φ : ℝ → ℝ) (x : ℝ) : Values :=
  ![d.E x,d.force x,wave (φ x),d.dr x,d.err x,P (φ x),Q (φ x),d.r x,d.z.D]
def vector (v : Values) : Fin 4 → ℂ :=
  ![first (v 0) (v 5),rhs (v 0) (v 1) (v 6),
    remU (v 0) (v 1) (v 2) (v 3) (v 4) (v 5),
    remV (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) (v 7) (v 8)]

theorem vector_c : Continuous vector := by
  apply continuous_pi
  intro i
  fin_cases i <;>
    simp [vector,first,remU,remV,moveE,moveV,moveL,rhs,dRhs,freq2] <;> fun_prop

end

/-! ## One absolute constant controls position and momentum corrections -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {φ : ℝ → ℝ}

theorem coefficients_bound :
    ∃ C : ℝ, ∀ d : Dial, Limited d → ∀ X φ, Lift d X φ →
      ∀ t∈Icc 0 X, ‖coefficients d φ t‖≤C := by
  obtain ⟨u,p⟩ := bound_P
  obtain ⟨v,q⟩ := bound_Q
  let B := 2*forceBound+Profile.scaleBound+|u|+|v|
  have a : 1≤B := by
    unfold B
    linarith only [forceBound_pos,Profile.scale_large,abs_nonneg u,abs_nonneg v]
  have f : 2*forceBound≤B := by
    unfold B
    linarith only [Profile.scale_large,abs_nonneg u,abs_nonneg v]
  refine ⟨B,?_⟩
  intro d h X φ l t i
  rw [pi_norm_le_iff_of_nonneg (zero_le_one.trans a)]
  intro j
  fin_cases j
  · exact (Dial.E_norm (l.active t i)).trans_le a
  · exact (h.force t).trans (by linarith only [f,forceBound_pos])
  · exact (wave_unit _).trans_le a
  · change ‖(d.dr t:ℂ)‖≤B
    rw [Complex.norm_real,Real.norm_eq_abs];exact (dr_bound h (l.active t i)).trans f
  · change ‖(d.err t:ℂ)‖≤B
    rw [Complex.norm_real,Real.norm_eq_abs];exact (l.err_bound h i).trans f
  · exact (p _).trans (by unfold B;linarith only [Profile.scale_large,forceBound_pos,le_abs_self u,abs_nonneg v])
  · exact (q _).trans (by unfold B;linarith only [Profile.scale_large,forceBound_pos,abs_nonneg u,le_abs_self v])
  · change ‖(d.r t:ℂ)‖≤B
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (d.r_nn t)]
    exact (d.r_le t).trans a
  · exact h.gen.trans (by unfold B;linarith only [forceBound_pos,abs_nonneg u,abs_nonneg v])

structure Correctors (M : ℝ) : Prop where
  large : 1≤M
  bound : ∀ {d}, Limited d → ∀ {X φ}, Lift d X φ →
    ∀ x∈Icc 0 X, ∀ j, ‖vector (coefficients d φ x) j‖≤M

theorem correctors : ∃ M, Correctors M := by
  obtain ⟨C,g⟩ := coefficients_bound
  obtain ⟨M,h⟩ := (isCompact_closedBall (0:Values) C).exists_bound_of_continuousOn
    vector_c.continuousOn
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro d y X φ l t i j
  exact (norm_le_pi_norm (vector (coefficients d φ t)) j).trans
    ((h _ (by simpa using g d y X φ l t i)).trans (le_max_right _ _))

structure Costs (d : Dial) (φ : ℝ → ℝ) (M t : ℝ) : Prop where
  cu : ‖d.CU φ t‖≤M*beat d/d.r t
  cv : ‖d.CV φ t‖≤M*beat d/d.r t^2
  ru : ‖d.RU φ t‖≤M*beat d/d.r t^2
  rv : ‖d.RV φ t‖≤M*beat d/d.r t^3

theorem Correctors.costs (c : Correctors M) (h : Limited d) (l : Lift d X φ)
    (i : x∈Icc 0 X) : Costs d φ M x := by
  have b := c.bound h l x i
  have w (j : Fin 4) (s : ℝ) (a : 0<s) :
      ‖(↑(beat d/s):ℂ)*vector (coefficients d φ x) j‖≤M*beat d/s := by
    have e := div_pos (beat_pos d) a
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos e,mul_comm,mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (b j) e.le
  have a := Dial.r_pos (l.active _ i)
  exact ⟨w 0 _ a,w 1 _ (sq_pos_of_pos a),w 2 _ (sq_pos_of_pos a),w 3 _ (pow_pos a 3)⟩

end

/-! ## Position and momentum have different error orders at the quarter turn -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {φ : ℝ → ℝ}

structure Central (d : Dial) (X : ℝ) : Prop where
  small : X < π/2
  limited : Limited d
  active : ∀ x ∈ Icc 0 X, d.κ ≤ d.r x
  lower : ∀ x ∈ Icc 0 X, cos x/2 ≤ d.r x

theorem cos_plus (u : 0≤x) (v : x<π/2) : 0<cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith only [pi_pos,u],v⟩

structure Approx (d : Dial) (M X : ℝ) (U V : ℝ → ℂ) : Prop where
  pointU : ∀ x ∈ Icc 0 X, ‖U x-d.U x‖ ≤ M*beat d/cos x
  pointV : ∀ x ∈ Icc 0 X, ‖V x-d.V x‖ ≤ M*beat d/cos x^2
  rateU : ∀ x ∈ Icc 0 X, ∃ a, HasDerivAt U a x ∧
    ‖a-d.V x‖ ≤ M*beat d/cos x^2
  rateV : ∀ x ∈ Icc 0 X, ∃ b, HasDerivAt V b x ∧
    ‖b+d.force x‖ ≤ M*beat d/cos x^3

theorem power_control (v : 0≤a) (w : 0<y) (u : y/2≤x) (n : ℕ) (i : n≤3) :
    a/x^n ≤ 8*a/y^n := by
  have b : 0<x := by linarith only [w,u]
  have a₀ : y^n≤8*x^n := by
    have m := pow_le_pow_left₀ w.le (show y≤2*x by linarith only [u]) n
    rw [mul_pow] at m
    exact m.trans (mul_le_mul_of_nonneg_right (show (2:ℝ)^n≤8 from
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) i).trans (by norm_num)) (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left a₀ v]

theorem Lift.approx (l : Lift d X φ) (f : Central d X) (m : Correctors M) :
    Approx d (8*M) X (fun t => d.U t-d.CU φ t) (fun t => d.V t-d.CV φ t) := by
  have v : 0 ≤ M*beat d := mul_nonneg (zero_le_one.trans m.large) (beat_pos d).le
  have b (x) (i : x ∈ Icc 0 X) (n : ℕ) (o : n≤3) :
      M*beat d/d.r x^n ≤ 8*M*beat d/cos x^n := by
    rw [mul_assoc 8]
    exact power_control v (cos_plus i.1 (i.2.trans_lt f.small)) (f.lower x i) n o
  constructor <;> intro x i
  · rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    exact (m.costs f.limited l i).cu.trans (by simpa only [pow_one] using b x i 1 (by decide))
  · rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    exact (m.costs f.limited l i).cv.trans (b x i 2 (by decide))
  · refine ⟨_,l.adjusted_U i,?_⟩
    rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    exact (m.costs f.limited l i).ru.trans (b x i 2 (by decide))
  · refine ⟨_,l.adjusted_V i,?_⟩
    rw [show -d.force x-d.RV φ x+d.force x= -d.RV φ x by abel,norm_neg]
    exact (m.costs f.limited l i).rv.trans (b x i 3 le_rfl)

theorem slow_residuals :
    ∃ M : ℝ, 1≤M ∧ ∀ {d : Dial} {X : ℝ}, Central d X → 0<X →
      ∃ U V, Approx d M X U V := by
  obtain ⟨C,k⟩ := correctors
  refine ⟨8*C,by linarith only [k.large],?_⟩
  intro d X f i
  obtain ⟨φ,l⟩ := lift i f.active
  exact ⟨_,_,l.approx f k⟩

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Lift.adjusted_U
#print axioms ClosedSimilarity.Limits.Excess.Lift.adjusted_V
#print axioms ClosedSimilarity.Limits.Excess.limited
#print axioms ClosedSimilarity.Limits.Excess.vector_c
#print axioms ClosedSimilarity.Limits.Excess.correctors
#print axioms ClosedSimilarity.Limits.Excess.Correctors.costs
#print axioms ClosedSimilarity.Limits.Excess.Lift.approx
#print axioms ClosedSimilarity.Limits.Excess.slow_residuals
