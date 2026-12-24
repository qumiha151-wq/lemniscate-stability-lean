import Migration.Carrier.ProfileConstruction.PulseExtension

/-! # Even heat profiles in the physical correction estimates -/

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

def damped (α : ℝ) (W : Coefficient) : Coefficient :=
  fun N m t q => damp α t * W N m t q

theorem damped_zero (W : Coefficient) : damped 0 W = W := by
  funext N m t q
  simp [damped,damp]

theorem damped_add (α : ℝ) (W U : Coefficient) :
    damped α (W+U)=damped α W+damped α U := by
  funext N m t q
  simp only [damped,Pi.add_apply,mul_add]

theorem heat_size {D : ℝ → ℝ → ℂ} (h : HeatFourier.Records k N α C X D)
    (n : 2≤N) (w : 1≤k) : Size k N 0 C (fun t q => damp α t*X t q) :=
  ⟨D,⟨h.cont,h.integrable n w,h.exact_at⟩,fun ξ q => by
    rw [TimeAlgebra.weight_zero]; exact h.bound ξ q⟩

theorem fixed_of_heat (c : 0≤C) (w : 1≤k)
    (h : ∀ᶠ N in atTop, ∀ m : SlowHeat.Band, m.m=count N →
      ∃ D, HeatFourier.Records k N α (C*N^a) (W N m) D) : Fixed k 0 a (damped α W) := by
  refine ⟨_,LogBound.const c,?_⟩
  filter_upwards [eventually_ge_atTop 2,h] with N n v m i
  obtain ⟨_,u⟩ := v m i
  exact heat_size u n w

/-- A local estimate needs to be proved only on the chosen band. The
cutoff makes the complementary case identically zero. -/
theorem fixed_on_area (H : Cutoff F) (c : 0≤C) (w : 1≤k)
    (h : ∀ᶠ N in atTop, ∀ m : SlowHeat.Band, m.m=count N → m=canonical m →
      ∃ D, HeatFourier.Records k N 0 (C*N^a) (fun t q => W N m t q * H.mask q) D) :
    Fixed k 0 a (H.area * W) := by
  refine ⟨_,LogBound.const c,?_⟩
  filter_upwards [eventually_ge_atTop 2,h] with N n v m i
  by_cases u : m=canonical m
  · obtain ⟨_,p⟩ := v m i u
    exact (heat_size p n w).congr fun t q => by
      change _=H.area N m t q * W N m t q
      rw [H.area_eq u]
      simp [damp,mul_comm]
  · change Size _ _ _ _ (H.area N m * W N m)
    rw [H.area_off u,zero_mul]
    exact (Size.zero _ _ _).mono (mul_nonneg c (rpow_nonneg (by linarith) _))

end

/-! ## Even heat profiles at the two spatial scales -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier
open TimeSynthesis (LogBound)
variable {N κ α t q a b C l ε : ℝ} {k J j ℓ : ℕ}
variable {f : Pulse.Profile} {F : Pulse.Family} {m : SlowHeat.Band}
variable {g : ℝ → ℝ} {W U : Coefficient} {X : Field} {A : Correction.Setup}
open EvenHeat
variable {H : Cutoff F} {v : ℝ → ℝ → ℝ} {u : ℝ → ℝ}

def firstData (F : Pulse.Family) (κ N : ℝ) := balanced (F.gain (amplitude N κ)) N

def evolve (v : ℝ → ℝ → ℝ) (J j : ℕ) : Coefficient := fun N _ => field (v N) J 0 j

def ratio (v : ℝ → ℝ → ℝ) (J : ℕ) : Coefficient := fun N _ => divided (v N) J 0

def evenSum (F : Pulse.Family) (J : ℕ) (κ : ℝ) (j : ℕ) :=
  evolve (firstData F κ) J j + evolve Lift.initial J j

def evenRatio (F : Pulse.Family) (J : ℕ) (κ : ℝ) :=
  ratio (firstData F κ) J + ratio Lift.initial J

theorem slope_eq (F : Pulse.Family) (J : ℕ) (κ : ℝ) :
    spatial sin * evenRatio F J κ=evenSum F J κ 1 := by
  funext N m t q
  simp only [evenRatio,evenSum,spatial,ratio,evolve,Pi.add_apply,Pi.mul_apply,
    mul_add,divided_eq]

theorem first_price (n : 0<N) (κ C : ℝ) :
    C*|amplitude N κ|^3/N=C*N^(-1-3*κ) := by
  rw [amplitude,abs_of_pos (rpow_pos_of_pos n _),← rpow_mul_natCast n.le,div_eq_mul_inv,
    mul_assoc,← rpow_neg_one,← rpow_add n]
  push_cast
  ring_nf

variable [hk : Fact (2≤k)]

theorem full_heat (F : Pulse.Family) (z : Regime k J κ) (e : α∈Icc (0:ℝ) (1/2)) :
    ∀ᶠ N in atTop, Global (firstData F κ N) k J α N 1
      (EvenHeat.Background.price F J k * N^(-1-3*κ)) ∧ Lift.Exact J k N α := by
  filter_upwards [EvenHeat.Background.eventually_window F z.pos z.range.2] with N n
  obtain ⟨a,b,_⟩ := EvenHeat.Background.estimates F n.gain n.large n.lift
    (show k≤J by have := z.order; omega) (le_trans (by decide : 1≤2) hk.out) e
  rw [first_price n.pos] at a
  exact ⟨a,b⟩

theorem first_evolve (F : Pulse.Family) (z : Regime k J κ) (e : α∈Icc (0:ℝ) (1/2))
    (i : j≤2) : Fixed k 0 (-1-3*κ) (damped α (evolve (firstData F κ) J j)) := by
  refine fixed_of_heat (EvenHeat.Background.price_pos F J k).le
    (le_trans (by decide : 1≤2) hk.out) ?_
  filter_upwards [full_heat F z e] with N n m _
  interval_cases j
  · exact ⟨_,n.1.height⟩
  · have h := n.1.slope
    rw [div_one] at h
    exact ⟨_,h⟩
  · have h := n.1.second
    rw [one_pow,div_one] at h
    exact ⟨_,h⟩

theorem first_ratio (F : Pulse.Family) (z : Regime k J κ) (e : α∈Icc (0:ℝ) (1/2)) :
    Fixed k 0 (-1-3*κ) (damped α (ratio (firstData F κ) J)) := by
  refine fixed_of_heat (EvenHeat.Background.price_pos F J k).le
    (le_trans (by decide : 1≤2) hk.out) ?_
  filter_upwards [full_heat F z e] with N n m _
  have h := n.1.ratio
  rw [one_pow,div_one] at h
  exact ⟨_,h⟩

end

/-! ## The two even solutions and their sharper common interior estimates -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier
open TimeSynthesis (LogBound)
variable {N κ α t q a b C l ε : ℝ} {k J j ℓ : ℕ}
variable {f : Pulse.Profile} {F : Pulse.Family} {m : SlowHeat.Band}
variable {g : ℝ → ℝ} {W U : Coefficient} {X : Field} {A : Correction.Setup}
open EvenHeat
variable {H : Cutoff F} {v : ℝ → ℝ → ℝ} {u : ℝ → ℝ}

variable [hk : Fact (2≤k)]

theorem even_height (F : Pulse.Family) (z : Regime k J κ) (e : α∈Icc (0:ℝ) (1/2)) :
    Fixed k 0 (-(81/100)) (damped α (evenSum F J κ 0)) := by
  rw [evenSum,damped_add]
  refine ((first_evolve F z e (j:=0) (by decide)).mono (by linarith [z.pos])).add
    (fixed_of_heat (Lift.price_pos J k).le (le_trans (by decide : 1≤2) hk.out) ?_)
  filter_upwards [full_heat F z e] with N n m _
  exact ⟨_,n.2.height⟩

theorem even_slope (F : Pulse.Family) (z : Regime k J κ) (e : α∈Icc (0:ℝ) (1/2)) :
    Fixed k 0 (-(615/1000)) (damped α (evenSum F J κ 1)) := by
  rw [evenSum,damped_add,show (-(615/1000):ℝ)= -(123/200) by norm_num]
  refine ((first_evolve F z e (j:=1) (by decide)).mono (by linarith [z.pos])).add
    (fixed_of_heat (Lift.price_pos J k).le (le_trans (by decide : 1≤2) hk.out) ?_)
  filter_upwards [full_heat F z e] with N n m _
  exact ⟨_,n.2.slope⟩

theorem even_bend (F : Pulse.Family) (z : Regime k J κ) (e : α∈Icc (0:ℝ) (1/2)) :
    Fixed k 0 (-(42/100)) (damped α (evenSum F J κ 2)) := by
  rw [evenSum,damped_add]
  refine ((first_evolve F z e (j:=2) (by decide)).mono (by linarith [z.pos])).add
    (fixed_of_heat (Lift.price_pos J k).le (le_trans (by decide : 1≤2) hk.out) ?_)
  filter_upwards [full_heat F z e] with N n m _
  exact ⟨_,n.2.second⟩

theorem even_ratio (F : Pulse.Family) (z : Regime k J κ) (e : α∈Icc (0:ℝ) (1/2)) :
    Fixed k 0 (-(42/100)) (damped α (evenRatio F J κ)) := by
  rw [evenRatio,damped_add]
  refine ((first_ratio F z e).mono (by linarith [z.pos])).add
    (fixed_of_heat (Lift.price_pos J k).le (le_trans (by decide : 1≤2) hk.out) ?_)
  filter_upwards [full_heat F z e] with N n m _
  exact ⟨_,n.2.ratio⟩

theorem lift_interior (H : Cutoff F) (z : Regime k J κ) (i : j≤2) :
    Fixed k 0 (-(201/200)) (H.area * evolve Lift.initial J j) := by
  refine fixed_on_area H (mul_nonneg (Off.constant_pos 4 j J k).le
    (mul_nonneg (Lift.amount_pos k).le H.pos)) (le_trans (by decide : 1≤2) hk.out) ?_
  filter_upwards [full_heat F z zero_mem] with N n m _ _
  have r := n.2.localized H.mask H.bound H.mask_cont H.pos H.even j i
  exact ⟨_,r.mono (by apply le_of_eq; ring)⟩

theorem even_interior (H : Cutoff F) (z : Regime k J κ) (i : j≤2) :
    Fixed k 0 (-1-3*κ) (H.area * evenSum F J κ j) := by
  have h := first_evolve F z zero_mem i
  rw [damped_zero] at h
  rw [evenSum,mul_add]
  exact (h.byCoeff (H.area_bound k)).add ((lift_interior H z i).mono (by linarith [z.range.2]))

end

/-! ## All reflection orders and the endpoint estimates with a moving width -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier
open TimeSynthesis (LogBound)
variable {N κ α t q a b C l ε : ℝ} {k J j ℓ : ℕ}
variable {f : Pulse.Profile} {F : Pulse.Family} {m : SlowHeat.Band}
variable {g : ℝ → ℝ} {W U : Coefficient} {X : Field} {A : Correction.Setup}
open EvenHeat
variable {H : Cutoff F} {v : ℝ → ℝ → ℝ} {u : ℝ → ℝ}

theorem field_reflection (u : ℝ → ℝ) (J j : ℕ) (t q : ℝ) :
    field u J 0 j t (π-q) = (-1:ℝ)^j * field u J 0 j t q := by
  rw [EvenHeat.field,EvenHeat.field,←tsum_mul_left]
  apply tsum_congr
  intro i
  rw [term,term,angular,angular,
    show harmonic i * (π-q)+j*(π/2) =
      (j*π-(harmonic i*q+j*(π/2))) + ((i+1:ℕ):ℝ)*(2*π)
      by rw [harmonic_eq]; push_cast; ring,cos_add_nat_mul_two_pi,cos_nat_mul_pi_sub]
  ring

theorem evolve_sign (v : ℝ → ℝ → ℝ) (J j : ℕ) (N : ℝ) (m : SlowHeat.Band) :
    Signed ((-1:ℂ)^j) (evolve v J j N m) := by
  intro t
  constructor
  · intro q
    apply congrArg Complex.ofReal
    simpa [evolve] using (field_periodic (v N) J 0 j t).nat_mul 2 q
  intro q
  simp only [evolve,field_reflection,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_one]

theorem even_sign (F : Pulse.Family) (J : ℕ) (κ : ℝ) (j : ℕ) (N : ℝ) (m : SlowHeat.Band) :
    Signed ((-1:ℂ)^j) (evenSum F J κ j N m) :=
  (evolve_sign _ _ _ _ _).add (evolve_sign _ _ _ _ _)

theorem damped_sign {σ : ℂ} (s : Signed σ (W N m)) (α : ℝ) :
    Signed σ (damped α W N m) := (Signed.constant (damp α)).even_mul s

theorem even_ends [hk : Fact (2≤k)] (F : Pulse.Family) (z : Regime k J κ)
    (e : α∈Icc (0:ℝ) (1/2)) :
    Fixed k 0 (-(42/100)) ((width J κ)⁻¹ * damped α (evenSum F J κ 1)) := by
  rw [←slope_eq]
  refine ((even_ratio F z e).byCoeff z.geometry.sine).congr (Eventually.of_forall fun N m _ => ?_)
  funext t q
  simp only [Pi.mul_apply,Pi.inv_apply,damped,div_eq_mul_inv]
  ring

end

end ProfileConstruction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ProfileConstruction.heat_size
#print axioms MigrationGeometry.Carrier.ProfileConstruction.fixed_of_heat
#print axioms MigrationGeometry.Carrier.ProfileConstruction.fixed_on_area
#print axioms MigrationGeometry.Carrier.ProfileConstruction.slope_eq
#print axioms MigrationGeometry.Carrier.ProfileConstruction.full_heat
#print axioms MigrationGeometry.Carrier.ProfileConstruction.first_evolve
#print axioms MigrationGeometry.Carrier.ProfileConstruction.first_ratio
#print axioms MigrationGeometry.Carrier.ProfileConstruction.even_height
#print axioms MigrationGeometry.Carrier.ProfileConstruction.even_slope
#print axioms MigrationGeometry.Carrier.ProfileConstruction.even_bend
#print axioms MigrationGeometry.Carrier.ProfileConstruction.even_ratio
#print axioms MigrationGeometry.Carrier.ProfileConstruction.lift_interior
#print axioms MigrationGeometry.Carrier.ProfileConstruction.even_interior
#print axioms MigrationGeometry.Carrier.ProfileConstruction.field_reflection
#print axioms MigrationGeometry.Carrier.ProfileConstruction.even_sign
#print axioms MigrationGeometry.Carrier.ProfileConstruction.damped_sign
#print axioms MigrationGeometry.Carrier.ProfileConstruction.even_ends
