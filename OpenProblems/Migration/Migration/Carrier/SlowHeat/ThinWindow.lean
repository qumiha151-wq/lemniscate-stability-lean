import Migration.Carrier.SlowHeat.LogDeviation

/-! # The exact scales in (3.1) for a solution of the odd heat problem with positive extension -/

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
namespace Parameters
variable {N κ : ℝ} {k J : ℕ}

def amplitude (N κ : ℝ) := N^(-κ)
def base (N κ : ℝ) := N^(-1-(7/2)*κ)
def peak (N : ℝ) := N^(-(78/100:ℝ))
def count (N : ℝ) := ⌈N^((23/100):ℝ)⌉₊

theorem base_eq (p : 0<N) (κ : ℝ) :
    base N κ = N⁻¹ * amplitude N κ ^ (7/2:ℝ) := by
  rw [base,amplitude,show -1-(7/2)*κ = -1+ -κ*(7/2) by ring,
    rpow_add p,rpow_neg p.le,rpow_one,rpow_mul p.le]

theorem base_pos (p : 0<N) (κ : ℝ) : 0 < base N κ := rpow_pos_of_pos p _
theorem peak_pos (p : 0<N) : 0<peak N := rpow_pos_of_pos p _

theorem count_pos (p : 0<N) : 0<count N := Nat.ceil_pos.mpr (rpow_pos_of_pos p _)

theorem ceil_bound (h : 1≤N) :
    N^(23/100:ℝ) ≤ (count N:ℝ) ∧ (count N:ℝ) ≤ 2*N^(23/100:ℝ) := by
  have p := zero_lt_one.trans_le h
  have i := rpow_pos_of_pos p (23/100:ℝ)
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one i.le).le.trans (by
    linarith [Real.one_le_rpow h (by norm_num : (0:ℝ)≤23/100)])⟩

theorem base_size (h : 1≤N) (a : κ∈Set.Icc (0:ℝ) (1/10000)) :
    N^(-(101/100:ℝ)) ≤ base N κ ∧ base N κ ≤ peak N := by
  have i := a.1
  have j := a.2
  exact ⟨rpow_le_rpow_of_exponent_le h (by linarith : -(101/100:ℝ) ≤ -1-(7/2)*κ),
    rpow_le_rpow_of_exponent_le h (by linarith : -1-(7/2)*κ ≤ -(78/100:ℝ))⟩

theorem relative_size (h : 1≤N) (a : κ∈Set.Icc (0:ℝ) (1/10000)) :
    peak N ≤ count N * base N κ := by
  have p := zero_lt_one.trans_le h
  have z := ((base_size h a).1)
  have i := mul_le_mul (ceil_bound h).1 z (rpow_pos_of_pos p _).le (Nat.cast_nonneg _)
  apply le_trans _ i
  rw [←rpow_add p,peak,show (23/100:ℝ) + -(101/100:ℝ) = -(78/100:ℝ) by norm_num]

theorem cap_bound (h : 1≤N) {B : Band} (b : B.m=count N) :
    B.cap ≤ 16*N^((46/100):ℝ) := by
  have p := zero_lt_one.trans_le h
  rw [Band.cap,b,show (46/100:ℝ) = 23/100*(↑(2:ℕ):ℝ) by norm_num,rpow_mul_natCast p.le]
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (ceil_bound h).2 zero_le_two) 2).trans_eq (by ring)

end Parameters

end

/-! ## Eventual thickness window and absorption of the logarithmic factor -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
open TimeFourier
namespace Parameters
variable {N κ : ℝ} {k J : ℕ}

def large (J : ℕ) (N : ℝ) := 1≤N ∧ 1 + cost J 0 ≤ N^(1/100:ℝ)
def admissible (κ : ℝ) := κ ∈ Set.Icc (0:ℝ) (1/10000)

theorem eventually_large (J : ℕ) : ∀ᶠ N in atTop, large J N := by
  exact (eventually_ge_atTop 1).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).eventually (eventually_ge_atTop _))

theorem band_width (h : large J N) (a : admissible κ) :
    base N κ + cost J 0 * peak N ≤ N^(-(77/100:ℝ)) := by
  have p := zero_lt_one.trans_le h.1
  have i := mul_le_mul_of_nonneg_right h.2 (peak_pos p).le
  rw [add_mul,one_mul] at i
  apply le_trans (add_le_add ((base_size h.1 a).2) le_rfl) (i.trans_eq _)
  rw [peak,←rpow_add p,show (1/100:ℝ)+ -(78/100:ℝ) = -(77/100:ℝ) by norm_num]

theorem log_ratio (h : large J N) (a : admissible κ) (B : Band) :
    log ((base N κ+peak N)/B.limit (base N κ) (peak N)) ≤ 2*log N := by
  have p := zero_lt_one.trans_le h.1
  have u := base_pos p κ
  have v := peak_pos p
  have i : base N κ+peak N ≤ 1 := by
    apply le_trans (add_le_add le_rfl (le_mul_of_one_le_left v.le (cost_ge J 0)))
    apply (band_width h a).trans
    exact Real.rpow_le_one_of_one_le_of_nonpos h.1 (by norm_num)
  have w := (base_size h.1 a).1.trans (B.limit_small v.le (base N κ)).1
  have j := u.trans_le (B.limit_small v.le (base N κ)).1
  rw [Real.log_div (by positivity) j.ne']
  have l := Real.log_le_log (rpow_pos_of_pos p _) w
  rw [Real.log_rpow p] at l
  linarith only [Real.log_nonneg h.1,Real.log_nonpos (by positivity) i,l]

theorem log_allowance (h : 1≤N) : log N ≤ 3*N^(47/100:ℝ) := by
  have p := zero_lt_one.trans_le h
  linarith [Real.log_le_rpow_div p.le (by norm_num : (0:ℝ)<47/100),rpow_pos_of_pos p (47/100:ℝ)]

theorem bandwidth (h : 1≤N) {B : Band} (b : B.m=count N) (k : ℕ) :
    B.cap^k ≤ 16^k * (N^(47/100:ℝ))^k := by
  rw [←mul_pow]
  exact pow_le_pow_left₀ B.cap_pos.le
    ((cap_bound h b).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le h (by norm_num)) (by norm_num))) k

end Parameters

end

/-! ## The time derivative norms of the log thickness at the scales of (3.1) -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
open TimeFourier
namespace Parameters
variable {N κ : ℝ} {k J : ℕ}

def thickness (B : Band) (J : ℕ) (N κ : ℝ) := B.thick J (base N κ) (peak N)
def finalValue (B : Band) (N κ : ℝ) := B.limit (base N κ) (peak N)
def logJet (B : Band) (J : ℕ) (N κ : ℝ) (j : ℕ) :=
  iteratedDeriv j (logOf (thickness B J N κ))

theorem integrated (w : k+1≤J) :
    ∃ C : ℝ, 0<C ∧ ∀ {N κ : ℝ}, large J N → admissible κ →
    ∀ B : Band, B.m = count N →
    let g := logJet B J N κ (k+1)
    Continuous g ∧ Integrable g ∧
    (∀ t, |g t| ≤ C * N^((47/100:ℝ)*↑(k+1:ℕ))) ∧
    (∫ t, |g t|) ≤ C * N^((47/100:ℝ)*↑(k+1:ℕ)) ∧
    (k=0 → (∫ t, |g t|) ≤ C * log N) := by
  obtain ⟨A,a,v⟩ := logarithmic_bounds w
  refine ⟨A*16^(k+1),by positivity,fun {N κ} h u B b => ?_⟩
  have p := zero_lt_one.trans_le h.1
  have d := (peak_pos p).le
  obtain ⟨c,i,l,r⟩ := v B d (base_pos p κ)
  have j := log_ratio h u B
  have y := B.cap_pos
  have z := Real.log_nonneg h.1
  rw [Real.rpow_mul_natCast p.le]
  refine ⟨c,i,fun t => ?_,?_,?_⟩
  · exact (l t).trans ((mul_le_mul_of_nonneg_left (bandwidth h.1 b (k+1)) a.le).trans_eq
      (mul_assoc ..).symm)
  · apply r.trans
    let s := N^(47/100:ℝ)
    calc
      _ ≤ 2*A*(16^k*s^k)*(2*(3*s)) := by
        have s₀ : 0<s := by unfold s; positivity
        apply le_trans (mul_le_mul_of_nonneg_left (j.trans
          (mul_le_mul_of_nonneg_left (log_allowance h.1) zero_le_two)) (by positivity))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (bandwidth h.1 b k) (by positivity)) (by positivity)
      _ ≤ A*16^(k+1)*s^(k+1) := by
        have s₀ : 0<s := by unfold s; positivity
        rw [pow_succ,pow_succ]
        linarith only [show 0≤A*16^k*s^k*s by positivity]
  · rintro rfl
    simp only [pow_zero,mul_one] at r ⊢
    exact r.trans (by nlinarith only [mul_le_mul_of_nonneg_left j a.le,mul_nonneg a.le z])

end Parameters

end

/-! ## The size and time assumptions of Section 3 with uniform constants -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
open TimeFourier
namespace Parameters
variable {N κ : ℝ} {k J : ℕ}

/-- The finite-regularity version of the thickness assumptions for the time inverse. -/
structure Control (J : ℕ) (N B₀ : ℝ) (C : ℕ → ℝ) (d : ℝ → ℝ) (limit : ℝ) : Prop where
  smooth : ContDiff ℝ J d
  range : ∀ t, d t ∈ Set.Icc (N^(-(101/100:ℝ))) (N^(-(77/100:ℝ)))
  ends : Tendsto d atBot (𝓝 limit) ∧ Tendsto d atTop (𝓝 limit)
  integrable : Integrable (fun t => log (d t) - log limit)
  distance : (∫ t, |log (d t) - log limit|) ≤ B₀
  derivatives : ∀ k, k+1≤J →
    let g := iteratedDeriv (k+1) (logOf d)
    0 < C k ∧ Continuous g ∧ Integrable g ∧
    (∀ t, |g t| ≤ C k * N^((47/100:ℝ)*↑(k+1:ℕ))) ∧
    (∫ t, |g t|) ≤ C k * N^((47/100:ℝ)*↑(k+1:ℕ)) ∧
    (k=0 → (∫ t, |g t|) ≤ C k * log N)

theorem controls (J : ℕ) :
    ∃ B₀ : ℝ, 0<B₀ ∧ ∃ C : ℕ → ℝ, ∀ᶠ N in atTop, 1≤N ∧
    (∃ B : Band, B.m=count N ∧ ∀ i, B.a i = cutoff (mode i / count N)) ∧
    ∀ κ : ℝ, admissible κ → ∀ B : Band, B.m = count N →
      Control J N B₀ C (thickness B J N κ) (finalValue B N κ) ∧
      ∀ t : ℝ, t≤0 → thickness B J N κ t = B.d (base N κ) (peak N) t := by
  have z := zero_lt_one.trans_le (cost_ge J 0)
  choose! C c u using (fun (k : ℕ) (h : k+1≤J) => integrated h)
  refine ⟨8*cost J 0,by positivity,C,?_⟩
  filter_upwards [eventually_large J] with N h
  have p := zero_lt_one.trans_le h.1
  refine ⟨h.1,⟨smoothBand _ (count_pos p),rfl,fun _ => rfl⟩,fun κ a B b => ?_⟩
  have w := (peak_pos p).le
  have i := base_pos p κ
  obtain ⟨v,r⟩ := B.logTail_integral w i J
  refine ⟨⟨B.thick_smooth _ _ _,?_,B.limit_both w J _,v,r.trans ?_,
    fun k l => ⟨c k l,u k l h a B b⟩⟩,fun t ht => B.thick_past _ _ _ ht⟩
  · intro t
    obtain ⟨f,g⟩ := B.thick_range w J (base N κ) t
    exact ⟨(base_size h.1 a).1.trans f,g.trans (band_width h a)⟩
  · rw [b,div_le_iff₀ (mul_pos (by exact_mod_cast count_pos p) i)]
    exact mul_le_mul_of_nonneg_left (relative_size h.1 a) (by positivity)

end Parameters

end

end SlowHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SlowHeat.Parameters.base_eq
#print axioms MigrationGeometry.Carrier.SlowHeat.Parameters.cap_bound
#print axioms MigrationGeometry.Carrier.SlowHeat.Parameters.relative_size
#print axioms MigrationGeometry.Carrier.SlowHeat.Parameters.band_width
#print axioms MigrationGeometry.Carrier.SlowHeat.Parameters.log_ratio
#print axioms MigrationGeometry.Carrier.SlowHeat.Parameters.integrated
#print axioms MigrationGeometry.Carrier.SlowHeat.Parameters.controls
