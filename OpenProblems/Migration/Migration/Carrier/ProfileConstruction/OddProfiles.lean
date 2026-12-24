import Migration.Carrier.ProfileConstruction.EvenProfiles

/-! # Odd heat profiles, with the stationary harmonic separated -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace ProfileConstruction

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier
open TimeSynthesis (LogBound)
variable {N κ α t q a b C l ε : ℝ} {k J j ℓ : ℕ}
variable {f : Pulse.Profile} {F : Pulse.Family} {m : SlowHeat.Band}
variable {g : ℝ → ℝ} {W U : Coefficient} {X : Field} {A : Correction.Setup}
open HeatFourier SlowHeat
open SpatialDifference
variable {H : Cutoff F} {φ : ℕ → ℝ → ℝ}

def oddHeat (J : ℕ) (κ : ℝ) (φ : ℕ → ℝ → ℝ) : Coefficient :=
  fun N m => Odd.field m J (base N κ) (peak N) φ

def oddRatio (J : ℕ) : Coefficient := fun N m => Odd.transient m J 0 (peak N) Odd.ratio

def standing (κ : ℝ) : Coefficient := fun N m _ _ => m.limit (base N κ) (peak N)

theorem odd_identity (J : ℕ) (κ : ℝ) :
    spatial sin * oddRatio J = oddHeat J κ Odd.slope - depth J κ * spatial cos := by
  funext N m t q
  exact Odd.quotient_identity m J (base N κ) (peak N) t q

theorem standing_bound (k : ℕ) (a : admissible κ) :
    Coeff k (floorPower κ) (standing κ) := by
  refine ⟨_,LogBound.const (by norm_num : (0:ℝ)≤5),?_⟩
  filter_upwards [eventually_ge_atTop 1] with N n m i
  obtain ⟨u,h⟩ := LocalOdd.limit_size n a i
  exact Acts.space k N (d:=fun _ => m.limit (base N κ) (peak N)) continuous_const
    (fun _ => (abs_of_pos ((base_pos (zero_lt_one.trans_le n) _).trans_le u)).trans_le h)

theorem band_cap (n : 16≤N) (v : m.m=count N) : m.cap≤N^2 := by
  have h : 2*(m.m:ℝ)≤N := by rw [v]; exact LocalOdd.cutoff_size n
  exact pow_le_pow_left₀ (by positivity) h _

theorem cheap_height (n : 1≤N) (v : m.m=count N) :
    4*peak N/m.m≤4*N^(-(101/100):ℝ) := by
  rw [v,div_le_iff₀ (by exact_mod_cast count_pos (zero_lt_one.trans_le n))]
  apply le_trans _ (mul_le_mul_of_nonneg_left (ceil_bound n).1
    (show 0≤4*N^(-(101/100):ℝ) by have := zero_lt_one.trans_le n; positivity))
  rw [mul_assoc,←rpow_add (zero_lt_one.trans_le n),peak]
  norm_num

theorem cheap_bend (n : 1≤N) (v : m.m=count N) :
    2*m.m*peak N≤4*N^(-(55/100):ℝ) := by
  have a := zero_lt_one.trans_le n
  rw [v]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ceil_bound n).2 (by norm_num : (0:ℝ)≤2)) (peak_pos a).le)
  rw [←mul_assoc, mul_assoc (2*2:ℝ),peak,← rpow_add a]
  norm_num

end

/-! ## Weighted decay of the nonstationary part, including the continuous ratio -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier
open TimeSynthesis (LogBound)
variable {N κ α t q a b C l ε : ℝ} {k J j ℓ : ℕ}
variable {f : Pulse.Profile} {F : Pulse.Family} {m : SlowHeat.Band}
variable {g : ℝ → ℝ} {W U : Coefficient} {X : Field} {A : Correction.Setup}
open HeatFourier SlowHeat
open SpatialDifference
variable {H : Cutoff F} {φ : ℕ → ℝ → ℝ}

variable [hk : Fact (2≤k)]

theorem odd_value (z : Regime k J κ) (e : α∈Icc (0:ℝ) (1/2)) :
    Fixed k 0 (-(101/100)) (damped α (oddHeat J κ Odd.height - standing κ * spatial sin)) := by
  have r := le_trans (by decide : 1≤2) hk.out
  have d := (Odd.budget_pos J k).le
  refine fixed_of_heat (mul_nonneg d (by norm_num : (0:ℝ)≤4)) r ?_
  filter_upwards [eventually_ge_atTop 16] with N n m i
  have h := Odd.global m (peak_pos (by linarith : 0<N)).le e (by linarith : 2≤N)
    (band_cap n i) r (by have := z.order; omega : k+1≤J) (base N κ)
  rw [mul_assoc]
  exact ⟨_,h.1.mono (mul_le_mul_of_nonneg_left (cheap_height (by linarith) i) d)⟩

theorem odd_slope (z : Regime k J κ) (e : α∈Icc (0:ℝ) (1/2)) :
    Fixed k 0 (-(78/100)) (damped α (oddHeat J κ Odd.slope - standing κ * spatial cos)) := by
  have r := le_trans (by decide : 1≤2) hk.out
  refine fixed_of_heat (Odd.budget_pos J k).le r ?_
  filter_upwards [eventually_ge_atTop 16] with N n m i
  have h := Odd.global m (peak_pos (by linarith : 0<N)).le e (by linarith : 2≤N)
    (band_cap n i) r (by have := z.order; omega : k+1≤J) (base N κ)
  exact ⟨_,h.2.1⟩

theorem odd_bend (z : Regime k J κ) (e : α∈Icc (0:ℝ) (1/2)) :
    Fixed k 0 (-(55/100)) (damped α (oddHeat J κ Odd.bend + standing κ * spatial sin)) := by
  have r := le_trans (by decide : 1≤2) hk.out
  have d := (Odd.budget_pos J k).le
  refine fixed_of_heat (mul_nonneg d (by norm_num : (0:ℝ)≤4)) r ?_
  filter_upwards [eventually_ge_atTop 16] with N n m i
  have h := Odd.global m (peak_pos (by linarith : 0<N)).le e (by linarith : 2≤N)
    (band_cap n i) r (by have := z.order; omega : k+1≤J) (base N κ)
  rw [mul_assoc]
  exact ⟨_,h.2.2.1.mono (mul_le_mul_of_nonneg_left (cheap_bend (by linarith) i) d)⟩

theorem odd_ratio (z : Regime k J κ) (e : α∈Icc (0:ℝ) (1/2)) :
    Fixed k 0 (-(55/100)) (damped α (oddRatio J)) := by
  have r := le_trans (by decide : 1≤2) hk.out
  have d := (Odd.budget_pos J k).le
  refine fixed_of_heat (mul_nonneg d (by norm_num : (0:ℝ)≤4)) r ?_
  filter_upwards [eventually_ge_atTop 16] with N n m i
  have h := Odd.global m (peak_pos (by linarith : 0<N)).le e (by linarith : 2≤N)
    (band_cap n i) r (by have := z.order; omega : k+1≤J) (base N κ)
  rw [mul_assoc]
  exact ⟨_,h.2.2.2.1.mono (mul_le_mul_of_nonneg_left (cheap_bend (by linarith) i) d)⟩

end

/-! ## Time derivative and cancellation off the turns on the selected band -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier
open TimeSynthesis (LogBound)
variable {N κ α t q a b C l ε : ℝ} {k J j ℓ : ℕ}
variable {f : Pulse.Profile} {F : Pulse.Family} {m : SlowHeat.Band}
variable {g : ℝ → ℝ} {W U : Coefficient} {X : Field} {A : Correction.Setup}
open HeatFourier SlowHeat
open SpatialDifference
variable {H : Cutoff F} {φ : ℕ → ℝ → ℝ}

variable [hk : Fact (2≤k)]

theorem odd_derivative (z : Regime k J κ) (e : α∈Icc (0:ℝ) (1/2)) :
    Fixed k 0 (-(32/100)) (damped α (fun N m t q =>
      deriv (fun s => oddHeat J κ Odd.slope N m s q) t)) := by
  have r := le_trans (by decide : 1≤2) hk.out
  have d := (Odd.budget_pos J k).le
  refine fixed_of_heat (mul_nonneg d (by norm_num : (0:ℝ)≤16)) r ?_
  filter_upwards [eventually_ge_atTop 16] with N n m i
  have p : 0<N := by linarith
  have h := Odd.global m (peak_pos p).le e (by linarith : 2≤N)
    (band_cap n i) r (by have := z.order; omega : k+1≤J) (base N κ)
  refine ⟨_,h.2.2.2.2.mono ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cap_bound (by linarith : 1≤N) i) d) (peak_pos p).le)
  rw [←mul_assoc, mul_assoc,peak,← rpow_add p]
  norm_num

theorem odd_localized (H : Cutoff F) (z : Regime k J κ) (e : α∈Icc (0:ℝ) (1/2))
    (n : 16≤N) (i : m.m=count N) (h : m=canonical m) :
    LocalOdd.Bounds m J k N α (base N κ) (peak N) H.bound (base N κ) H.mask := by
  have p : 0<N := by linarith
  have c : 2*(m.m:ℝ)≤N := by rw [i]; exact LocalOdd.cutoff_size n
  have t := LocalOdd.off_turns m.pos c e (le_trans (by decide : 1≤2) hk.out)
    (by have := z.order; omega : k+1≤J) (peak_pos p).le H.mask_cont H.pos H.odd (base N κ)
  rw [h]
  refine t.mono H.pos ?_
  rw [i,div_le_iff₀ (by exact_mod_cast count_pos p),mul_comm]
  exact relative_size (by linarith) z.range

theorem interior_price (H : Cutoff F) (j J k : ℕ) :
    0 ≤ 37 * LocalOdd.price 2 j J k * H.bound :=
  mul_nonneg (mul_nonneg (by norm_num) (LocalOdd.price_pos _ _ _ _).le) H.pos

theorem interior_value (H : Cutoff F) (z : Regime k J κ) :
    Fixed k 0 (floorPower κ) (H.area * (oddHeat J κ Odd.height - standing κ * spatial sin)) := by
  refine fixed_on_area H (interior_price H 0 J k) (le_trans (by decide : 1≤2) hk.out) ?_
  filter_upwards [eventually_ge_atTop 16] with N n m i h
  exact ⟨_,(odd_localized H z zero_mem n i h).value.mono
    (by apply le_of_eq; rw [floorPower,base]; ring)⟩

theorem interior_slope (H : Cutoff F) (z : Regime k J κ) :
    Fixed k 0 (floorPower κ) (H.area * (oddHeat J κ Odd.slope - standing κ * spatial cos)) := by
  refine fixed_on_area H (interior_price H 1 J k) (le_trans (by decide : 1≤2) hk.out) ?_
  filter_upwards [eventually_ge_atTop 16] with N n m i h
  exact ⟨_,(odd_localized H z zero_mem n i h).first.mono
    (by apply le_of_eq; rw [floorPower,base]; ring)⟩

theorem interior_bend (H : Cutoff F) (z : Regime k J κ) :
    Fixed k 0 (floorPower κ) (H.area * (oddHeat J κ Odd.bend + standing κ * spatial sin)) := by
  refine fixed_on_area H (interior_price H 2 J k) (le_trans (by decide : 1≤2) hk.out) ?_
  filter_upwards [eventually_ge_atTop 16] with N n m i h
  exact ⟨_,(odd_localized H z zero_mem n i h).second.mono
    (by apply le_of_eq; rw [floorPower,base]; ring)⟩

end

/-! ## Restore the stationary mode without charging it a decaying Fourier norm -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier
open TimeSynthesis (LogBound)
variable {N κ α t q a b C l ε : ℝ} {k J j ℓ : ℕ}
variable {f : Pulse.Profile} {F : Pulse.Family} {m : SlowHeat.Band}
variable {g : ℝ → ℝ} {W U : Coefficient} {X : Field} {A : Correction.Setup}
open HeatFourier SlowHeat
open SpatialDifference
variable {H : Cutoff F} {φ : ℕ → ℝ → ℝ}

variable [hk : Fact (2≤k)]

theorem standing_sin (k : ℕ) (a : admissible κ) :
    Coeff k (floorPower κ) (standing κ * spatial sin) :=
  (standing_bound k a).mul (Coeff.sine k) (by simp)

theorem standing_cos (k : ℕ) (a : admissible κ) :
    Coeff k (floorPower κ) (standing κ * spatial cos) :=
  (standing_bound k a).mul (Coeff.cosine k) (by simp)

theorem heat_height (z : Regime k J κ) :
    Coeff k (floorPower κ) (oddHeat J κ Odd.height) := by
  have h := odd_value z zero_mem
  rw [damped_zero] at h
  have a : -(101/100)≤floorPower κ := by unfold floorPower; linarith [z.range.2]
  simpa only [sub_add_cancel] using (h.coeff.mono a).add (standing_sin k z.range)

theorem heat_slope (z : Regime k J κ) :
    Coeff k (-(78/100)) (oddHeat J κ Odd.slope) := by
  have h := odd_slope z zero_mem
  rw [damped_zero] at h
  have a : floorPower κ≤ -(78/100) := by unfold floorPower; linarith [z.pos]
  simpa only [sub_add_cancel] using h.coeff.add ((standing_cos k z.range).mono a)

theorem heat_bend (z : Regime k J κ) :
    Coeff k (-(55/100)) (oddHeat J κ Odd.bend) := by
  have h := odd_bend z zero_mem
  rw [damped_zero] at h
  have a : floorPower κ≤ -(55/100) := by unfold floorPower; linarith [z.pos]
  simpa only [add_sub_cancel_right] using h.coeff.sub ((standing_sin k z.range).mono a)

theorem heat_local_height (H : Cutoff F) (z : Regime k J κ) :
    Coeff k (floorPower κ) (H.area * oddHeat J κ Odd.height) := by
  have h := interior_value H z
  rw [mul_sub] at h
  simpa only [sub_add_cancel] using h.coeff.add
    ((H.area_bound k).mul (standing_sin k z.range) (by simp))

theorem heat_local_slope (H : Cutoff F) (z : Regime k J κ) :
    Coeff k (floorPower κ) (H.area * oddHeat J κ Odd.slope) := by
  have h := interior_slope H z
  rw [mul_sub] at h
  simpa only [sub_add_cancel] using h.coeff.add
    ((H.area_bound k).mul (standing_cos k z.range) (by simp))

theorem heat_local_bend (H : Cutoff F) (z : Regime k J κ) :
    Coeff k (floorPower κ) (H.area * oddHeat J κ Odd.bend) := by
  have h := interior_bend H z
  rw [mul_add] at h
  simpa only [add_sub_cancel_right] using h.coeff.sub
    ((H.area_bound k).mul (standing_sin k z.range) (by simp))

end

/-! ## Parity for the height, slope and curvature on the whole line -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier
open TimeSynthesis (LogBound)
variable {N κ α t q a b C l ε : ℝ} {k J j ℓ : ℕ}
variable {f : Pulse.Profile} {F : Pulse.Family} {m : SlowHeat.Band}
variable {g : ℝ → ℝ} {W U : Coefficient} {X : Field} {A : Correction.Setup}
open HeatFourier SlowHeat
open SpatialDifference
variable {H : Cutoff F} {φ : ℕ → ℝ → ℝ}

theorem sine_mode (i : ℕ) (q : ℝ) :
    sin (mode i*(q+2*π))=sin (mode i*q) ∧ sin (mode i*(π-q))=sin (mode i*q) := by
  have h : mode i*(q+2*π)=mode i*q+↑(2*i+1:ℕ)*(2*π) := by
    unfold mode; push_cast; ring
  have u : mode i*(π-q)=π-mode i*q+↑i*(2*π) := by unfold mode; ring
  simp only [h,u,sin_add_nat_mul_two_pi,sin_pi_sub,and_self]

theorem odd_sign (J : ℕ) (κ N : ℝ) (m : SlowHeat.Band) :
    Signed 1 (oddHeat J κ Odd.height N m) ∧
    Signed (-1) (oddHeat J κ Odd.slope N m) ∧
    Signed 1 (oddHeat J κ Odd.bend N m) := by
  refine ⟨?_,?_,?_⟩
  · intro t
    constructor <;> intro q <;>
      simp only [oddHeat,Odd.field_sum,Odd.height,(sine_mode _ q).1,(sine_mode _ q).2,one_mul]
  · intro t
    constructor <;> intro q
    · exact congrArg Complex.ofReal
        (SlowSource.heat_slope_sign m J (base N κ) (peak N) t q).1
    · rw [neg_one_mul,←Complex.ofReal_neg]
      exact congrArg Complex.ofReal
        (SlowSource.heat_slope_sign m J (base N κ) (peak N) t q).2
  · intro t
    constructor <;> intro q <;>
      simp only [oddHeat,Odd.field_sum,Odd.bend,(sine_mode _ q).1,(sine_mode _ q).2,one_mul]

theorem odd_past (A : Correction.Setup) (u : t≤0) (q : ℝ) :
    oddHeat A.J A.κ Odd.height A.N A.S t q=A.S.U A.e A.D t q ∧
    oddHeat A.J A.κ Odd.slope A.N A.S t q=A.S.Z A.e A.D t q ∧
    oddHeat A.J A.κ Odd.bend A.N A.S t q=A.S.Zq A.e A.D t q :=
  Odd.past A.S A.J u A.e A.D q

end

end ProfileConstruction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ProfileConstruction.odd_identity
#print axioms MigrationGeometry.Carrier.ProfileConstruction.standing_bound
#print axioms MigrationGeometry.Carrier.ProfileConstruction.band_cap
#print axioms MigrationGeometry.Carrier.ProfileConstruction.cheap_height
#print axioms MigrationGeometry.Carrier.ProfileConstruction.cheap_bend
#print axioms MigrationGeometry.Carrier.ProfileConstruction.odd_value
#print axioms MigrationGeometry.Carrier.ProfileConstruction.odd_slope
#print axioms MigrationGeometry.Carrier.ProfileConstruction.odd_bend
#print axioms MigrationGeometry.Carrier.ProfileConstruction.odd_ratio
#print axioms MigrationGeometry.Carrier.ProfileConstruction.odd_derivative
#print axioms MigrationGeometry.Carrier.ProfileConstruction.odd_localized
#print axioms MigrationGeometry.Carrier.ProfileConstruction.interior_value
#print axioms MigrationGeometry.Carrier.ProfileConstruction.interior_slope
#print axioms MigrationGeometry.Carrier.ProfileConstruction.interior_bend
#print axioms MigrationGeometry.Carrier.ProfileConstruction.heat_height
#print axioms MigrationGeometry.Carrier.ProfileConstruction.heat_slope
#print axioms MigrationGeometry.Carrier.ProfileConstruction.heat_bend
#print axioms MigrationGeometry.Carrier.ProfileConstruction.heat_local_height
#print axioms MigrationGeometry.Carrier.ProfileConstruction.heat_local_slope
#print axioms MigrationGeometry.Carrier.ProfileConstruction.heat_local_bend
#print axioms MigrationGeometry.Carrier.ProfileConstruction.odd_sign
#print axioms MigrationGeometry.Carrier.ProfileConstruction.odd_past
