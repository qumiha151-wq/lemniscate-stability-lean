import Migration.Carrier.ChartRecovery.PhysicalChart

/-! # Explicit fast inputs, positive time multiplier and common interior cutoff -/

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

def fast (k : ℕ) (κ α : ℝ) (f : Pulse.Profile) : Coefficient :=
  fun N _ t q => damp α t * jet (k+2) 0 (fastPath f (amplitude N κ) N q) (N^2*t)

theorem fast_past (n : 0<N) (u : t≤0) (k : ℕ) (κ α : ℝ) (f : Pulse.Profile)
    (m : SlowHeat.Band) (q : ℝ) :
    fast k κ α f N m t q = damp α t*f (amplitude N κ) N t q := by
  rw [fast,jet_zero _ (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) u),fastPath,
    mul_div_cancel_left₀ _ (by positivity)]

theorem plain (n : 0<N) (u : t≤0) (k : ℕ) (κ : ℝ) (f : Pulse.Profile)
    (m : SlowHeat.Band) (q : ℝ) :
    fast k κ 0 f N m t q = f (amplitude N κ) N t q := by
  simp [fast_past n u,damp]

theorem weighted (n : 0<N) (u : t≤0) (k : ℕ) (κ : ℝ) (f : Pulse.Profile)
    (m : SlowHeat.Band) (q : ℝ) :
    fast k κ (1/2) f N m t q = f (amplitude N κ) N t q / exp (t/2) := by
  rw [fast_past n u,damp,show (-(1/2:ℝ))*t=-(t/2) by ring,exp_neg,← div_eq_inv_mul]

theorem fast_size (h : Pulse.Fast ε g f) (u : α∈Icc (0:ℝ) (1/2)) (n : 2≤N)
    (l : |amplitude N κ|≤ε/2) (c : ∀ t≤0, Continuous (f (amplitude N κ) N t))
    (r : Recovers k α f (amplitude N κ) N)
    (w : ∀ q ξ, ‖data k α f (amplitude N κ) N q ξ‖ ≤ C*(μ ξ ^ ℓ * envelope k N ξ))
    (m : SlowHeat.Band) : Size k N ℓ C (fast k κ α f N m) := by
  obtain ⟨D,_,a⟩ := TimeFourier.uniform h
  refine ⟨fun ξ q => data k α f (amplitude N κ) N q ξ,⟨data_continuous h u l n c k,
    fun q => (r q).2.1,fun t q => ?_⟩,fun ξ q => w q ξ⟩
  have b := a _ l _ n q
  have i : Integrable (signal k α N (fastPath f (amplitude N κ) N q)) :=
    b.integrable u n (by omega)
  have v : Continuous (signal k α N (fastPath f (amplitude N κ) N q)) :=
    continuous_iff_continuousAt.mpr fun t => (wave_deriv (by omega) b.smooth t).continuousAt
  exact congrFun (inverse_transform i (r q).2.1 v) t

end

/-! ## All fast components at the exact powers used in the nonlinear load -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier
open TimeSynthesis (LogBound)
variable {N κ α t q a b C l ε : ℝ} {k J j ℓ : ℕ}
variable {f : Pulse.Profile} {F : Pulse.Family} {m : SlowHeat.Band}
variable {g : ℝ → ℝ} {W U : Coefficient} {X : Field} {A : Correction.Setup}

theorem fast_bound {w : ℝ → ℝ} (h : Pulse.Fast F.ε g f)
    (e : TimeFourier.Estimate F.ε k ℓ w f)
    (z : Regime k J κ) (u : α∈Icc (0:ℝ) (1/2))
    (c : ∀ l N, |l|≤F.ε → 1≤N → ∀ t≤0, Continuous (f l N t))
    (r : ∀ N : ℝ, 2≤N → w N≤N^a) (i : -κ+a≤b) :
    Fixed k ℓ b (fast k κ α f) := by
  obtain ⟨C,p,v⟩ := e
  refine ⟨_,LogBound.const p.le,?_⟩
  filter_upwards [EvenHeat.Background.eventually_window F z.pos z.range.2] with N n m _
  obtain ⟨s,l⟩ := v _ u _ n.pulse N n.large
  have y := fast_size h u n.large n.pulse (c _ _ n.gain (by linarith [n.large])) s l m
  refine y.mono ?_
  rw [mul_assoc,abs_of_pos (show 0<amplitude N κ from rpow_pos_of_pos n.pos _)]
  apply mul_le_mul_of_nonneg_left _ p.le
  apply le_trans (mul_le_mul_of_nonneg_left (r N n.large) (rpow_pos_of_pos n.pos (-κ)).le)
  rw [← rpow_add n.pos]
  exact rpow_le_rpow_of_exponent_le (by linarith [n.large]) i

structure PulseBounds (F : Pulse.Family) (k : ℕ) (κ α : ℝ) : Prop where
  height : Fixed k 0 (-1-κ) (fast k κ α F.y)
  slope : Fixed k 0 (-κ) (fast k κ α F.z)
  bend : Fixed k 1 (-κ) (fast k κ α F.zq)
  density : Fixed k 0 (-κ) (fast k κ α F.B)
  current : Fixed k 1 (-κ) (fast k κ α F.I)
  height_error : Fixed k 1 (-2-κ) (fast k κ α F.heightError)
  mass_error : Fixed k 0 (-2-κ) (fast k κ α F.massError)

theorem pulse_bounds [hk : Fact (2≤k)] (F : Pulse.Family) (z : Regime k J κ)
    (u : α∈Icc (0:ℝ) (1/2)) : PulseBounds F k κ α := by
  have v := pulse_estimates F (le_trans (by decide : 1≤2) hk.out)
  have i (N : ℝ) (_ : 2≤N) : 1≤N^(0:ℝ) := by simp
  have j (N : ℝ) (n : 2≤N) : N⁻¹^2≤N^(-2:ℝ) := by
    rw [rpow_neg (by linarith : 0≤N),rpow_two,inv_pow]
  refine ⟨fast_bound F.fast_y v.height z u (fun _ _ a b t _ => (F.y_smooth a b t).continuous)
    (a:= -1) (fun _ _ => by rw [rpow_neg_one]) (by linarith),
    fast_bound F.fast_z v.slope z u (fun _ _ a b t _ => (F.z_smooth a b t).continuous) i (by linarith),
    fast_bound F.fast_zq v.slope_derivative z u ?_ i (by linarith),
    fast_bound F.fast_B v.strain z u (fun _ _ a b _ h => (F.B_smooth a b h).continuous) i (by linarith),
    fast_bound F.fast_I v.current z u (fun _ _ a b _ h => (F.I_smooth a b h).continuous) i (by linarith),
    fast_bound F.fast_E v.height_error z u (fun _ _ a b _ h => (height_smooth F a b h).continuous)
      j (by linarith),
    fast_bound F.fast_P v.mass_error z u (fun _ _ a b _ h => mass_cont F a b h) j (by linarith)⟩
  exact fun _ _ a b t _ => (contDiff_infty_iff_deriv.mp (F.z_smooth a b t)).2.continuous

end

/-! ## The positive time weight from a single reflected heat mode -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier
open TimeSynthesis (LogBound)
variable {N κ α t q a b C l ε : ℝ} {k J j ℓ : ℕ}
variable {f : Pulse.Profile} {F : Pulse.Family} {m : SlowHeat.Band}
variable {g : ℝ → ℝ} {W U : Coefficient} {X : Field} {A : Correction.Setup}

theorem half_mem : (1/2:ℝ) ∈ Icc (0:ℝ) (1/2) := ⟨by norm_num,le_rfl⟩
theorem zero_mem : (0:ℝ) ∈ Icc (0:ℝ) (1/2) := ⟨le_rfl,by norm_num⟩

def timeWeight (J : ℕ) : Coefficient :=
  fun _ _ t _ => damp (1/2) t * SlowHeat.Reflection.atom J 1 t

theorem weight_past (u : t≤0) (J : ℕ) (N : ℝ) (m : SlowHeat.Band) (q : ℝ) :
    timeWeight J N m t q=exp (t/2) := by
  rw [timeWeight,SlowHeat.Reflection.past_atom _ _ u,damp,← exp_add]
  congr 1; ring

theorem weight_fixed (p : 0<J) (l : k≤J) : Fixed k 0 0 (timeWeight J) := by
  have y := HeatFourier.fee_pos J
  refine ⟨_,LogBound.const (show 0≤HeatFourier.fee J*2^k by positivity),?_⟩
  filter_upwards [eventually_ge_atTop 2] with N n m _
  have b : scale N 1 ≤ 2 := by
    simp only [scale,abs_one]
    have z : 1/N^2≤1 := (div_le_one (by positivity)).mpr (by nlinarith)
    linarith
  obtain ⟨c,i,e⟩ := HeatFourier.recover half_mem (le_refl 1) p
  refine ⟨fun ξ _ => HeatFourier.multiplier J 0 (1/2) 1 ξ,⟨c.comp continuous_fst,
    fun _ => i,fun t _ => congrFun e t⟩,fun ξ _ => ?_⟩
  rw [rpow_zero,mul_one,TimeAlgebra.weight_zero]
  have j := HeatFourier.decay half_mem (le_refl 1) (show 0+k≤J by omega) N ξ
  rw [pow_zero,mul_one] at j
  exact j.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (scale_pos _ _).le b k) y.le) (envelope_pos _ _ _).le)

theorem weight_coeff [hk : Fact (2≤k)] (z : Regime k J κ) : Coeff k 0 (timeWeight J) := by
  have r := z.order
  exact (weight_fixed (by omega) (by omega : k≤J)).coeff

end

/-! ## The real extension preserves reflection and periodicity of the profile -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier
open TimeSynthesis (LogBound)
variable {N κ α t q a b C l ε : ℝ} {k J j ℓ : ℕ}
variable {f : Pulse.Profile} {F : Pulse.Family} {m : SlowHeat.Band}
variable {g : ℝ → ℝ} {W U : Coefficient} {X : Field} {A : Correction.Setup}

theorem reflect_scale {f g : ℝ → ℝ} (m : ℕ) (a t : ℝ) (h : ∀ y≤0, f y=a*g y) :
    jet m 0 f t = a*jet m 0 g t := by
  rcases le_total t 0 with u|u
  · rw [jet_zero _ u,jet_zero _ u,h _ u]
  simp only [jet,iteratedDerivWithin_zero,future (Nat.zero_le m) u,reflected,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h _ ((goes_back u i).trans (neg_nonpos.mpr u))]
  ring

theorem fast_scale {r : ℝ}
    (e : ∀ t≤0, f (amplitude N κ) N t q = a*f (amplitude N κ) N t r)
    (k : ℕ) (α t : ℝ) (m : SlowHeat.Band) :
    fast k κ α f N m t q=a*fast k κ α f N m t r := by
  have h : ∀ y≤0, fastPath f (amplitude N κ) N q y=
      a*fastPath f (amplitude N κ) N r y :=
    fun y u => e _ (div_nonpos_of_nonpos_of_nonneg u (sq_nonneg N))
  simp only [fast,reflect_scale _ _ _ h,mul_left_comm _ a]

theorem fast_sign (y : ∀ t≤0, Function.Periodic (f (amplitude N κ) N t) π)
    (w : ∀ t≤0, ∀ q, f (amplitude N κ) N t (π-q)=a*f (amplitude N κ) N t q)
    (k : ℕ) (α : ℝ) (m : SlowHeat.Band) : Signed (a:ℂ) (fast k κ α f N m) := by
  intro t
  constructor
  · intro q
    have h : ∀ u≤0, f (amplitude N κ) N u (q+2*π)=1*f (amplitude N κ) N u q := by
      intro u v
      simpa using (y u v).nat_mul 2 q
    simp only [fast_scale h k α t m,one_mul]
  intro q
  rw [← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (fast_scale (fun u h => w u h q) k α t m)

theorem fast_even (h : ∀ t≤0, Pulse.Symmetry (f (amplitude N κ) N t))
    (k : ℕ) (α : ℝ) (m : SlowHeat.Band) : Signed 1 (fast k κ α f N m) := by
  simpa only [Complex.ofReal_one] using fast_sign (a:=1) (f:=f) (N:=N) (κ:=κ)
    (fun t u => (h t u).period) (fun t u q => by simpa using ((h t u) q).2) k α m

theorem fast_odd (h : ∀ t≤0, Pulse.OddReflection (f (amplitude N κ) N t))
    (k : ℕ) (α : ℝ) (m : SlowHeat.Band) : Signed (-1) (fast k κ α f N m) := by
  simpa only [Complex.ofReal_neg,Complex.ofReal_one] using fast_sign (a:= -1) (f:=f) (N:=N) (κ:=κ)
    (fun t u => (h t u).period) (fun t u q => by simpa using ((h t u) q).2) k α m

theorem odd_deriv (h : Pulse.OddReflection g) : Pulse.Symmetry (deriv g) := by
  intro q
  constructor
  · have i := deriv_comp_neg g q
    rw [show (fun y => g (-y)) = -g from funext (fun y => (h y).1),deriv.neg] at i
    exact (neg_inj.mp i).symm
  have i := deriv_comp_const_sub g π q
  rw [show (fun y => g (π-y)) = -g from funext (fun y => (h y).2),deriv.neg] at i
  exact (neg_inj.mp i).symm

end

/-! ## All reflections and the vanishing pulse data outside the fixed support -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier
open TimeSynthesis (LogBound)
variable {N κ α t q a b C l ε : ℝ} {k J j ℓ : ℕ}
variable {f : Pulse.Profile} {F : Pulse.Family} {m : SlowHeat.Band}
variable {g : ℝ → ℝ} {W U : Coefficient} {X : Field} {A : Correction.Setup}

structure PulseSigns (F : Pulse.Family) (k : ℕ) (κ N α : ℝ) (m : SlowHeat.Band) : Prop where
  height : Signed 1 (fast k κ α F.y N m)
  slope : Signed (-1) (fast k κ α F.z N m)
  bend : Signed 1 (fast k κ α F.zq N m)
  strain : Signed 1 (fast k κ α F.B N m)
  current : Signed (-1) (fast k κ α F.I N m)
  height_error : Signed 1 (fast k κ α F.heightError N m)
  mass_error : Signed 1 (fast k κ α F.massError N m)

theorem pulse_signs (w : EvenHeat.Background.Window F N κ) (k : ℕ) (α : ℝ) (m : SlowHeat.Band) :
    PulseSigns F k κ N α m := by
  have n : 1≤N := by linarith [w.large]
  exact ⟨fast_even (fun _ _ => F.y_symm _ _ _) _ _ _,
    fast_odd (fun t _ => F.z_symm w.gain n t) _ _ _,
    fast_even (fun t _ => odd_deriv (F.z_symm w.gain n t)) _ _ _,
    fast_even (fun t _ => F.B_symm w.gain n t) _ _ _,
    fast_odd (fun _ b => F.I_symm w.gain n b) _ _ _,
    fast_even (fun _ b => (residual_symmetries F w.gain n b).1) _ _ _,
    fast_even (fun _ b => (residual_symmetries F w.gain n b).2) _ _ _⟩

theorem physical_support (A : Correction.Setup) (t q a : ℝ)
    (h : Pulse.Fold.angle q ∈ A.F.A.K → sin q*a=1) :
    Support (A.input t q) a := by
  by_cases v : Pulse.Fold.angle q ∈ A.F.A.K
  · exact Or.inl (h v)
  have d : deriv (A.F.z A.l A.N t) q=0 :=
    ((hasDerivAt_const q (0:ℝ)).congr_of_eventuallyEq
      ((A.F.A.absent v).mono fun _ w => A.F.absent_z w A.l A.N t)).deriv
  exact Or.inr ⟨A.F.absent_B v _ _ _,A.F.absent_z v _ _ _,d,A.F.absent_I v _ _ _,
    (A.F.absent_errors v _ _ _).2⟩

end

/-! ## A single fourth-order cutoff for the two off-turn estimates -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier
open TimeSynthesis (LogBound)
variable {N κ α t q a b C l ε : ℝ} {k J j ℓ : ℕ}
variable {f : Pulse.Profile} {F : Pulse.Family} {m : SlowHeat.Band}
variable {g : ℝ → ℝ} {W U : Coefficient} {X : Field} {A : Correction.Setup}

open Pulse.Fold

structure Cutoff (F : Pulse.Family) where
  val : ℝ → ℝ
  bound : ℝ
  pos : 0≤bound
  cont : Continuous val
  size : ∀ q, |val q|≤bound
  sign : Signed 1 (fun _ q => val q)
  pulse : ∀ q, angle q ∈ F.A.K → sin q * val q = 1
  odd : ∀ q, |sin q*val q| ≤ bound * sin q ^ 2
  even : EvenHeat.Off.Away (fun q => sin q*val q) bound 4

theorem cutoff_floor (F : Pulse.Family) :
    ∃ a : ℝ, 0<a ∧ ∀ q, angle q ∈ F.A.K → a ≤ sin q ^ 4 := by
  obtain ⟨q,v,_⟩ := F.A.active
  obtain ⟨x,h,z⟩ := F.A.compact.exists_isMinOn ⟨q,v⟩ (continuous_sin.pow 4).continuousOn
  have t := F.A.inside h
  have p := sin_pos_of_pos_of_lt_pi t.1 (by linarith [t.2,pi_pos])
  refine ⟨sin x ^ 4,by positivity,fun y i => ?_⟩
  have w : sin x ^ 4 ≤ sin (angle y)^4 := z i
  rw [sin_angle,Even.pow_abs (by decide : Even 4)] at w
  exact w

/-- The mask sin q · val q equals one on the pulse and vanishes to fourth
order at the turns, so it is admissible in both angular cancellation lemmas. -/
theorem cutoff_exists (F : Pulse.Family) : Nonempty (Cutoff F) := by
  obtain ⟨a,p,w⟩ := cutoff_floor F
  let H : ℝ → ℝ := fun q => sin q^3 / max a (sin q^4)
  have s (q : ℝ) : |H q|≤ |sin q|^3/a := by
    have u : 0<max a (sin q^4) := p.trans_le (le_max_left _ _)
    rw [show H q=_ from rfl,abs_div,abs_pow,abs_of_pos u]
    exact div_le_div_of_nonneg_left (by positivity) p (le_max_left _ _)
  have l (q : ℝ) : |sin q*H q| ≤ a⁻¹ * |sin q|^4 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (s q) (abs_nonneg _)).trans_eq (by ring)
  refine ⟨⟨H,a⁻¹,by positivity,?_,?_,?_,?_,?_,?_⟩⟩
  · exact (continuous_sin.pow 3).div (continuous_const.max (continuous_sin.pow 4))
      (fun q => (p.trans_le (le_max_left a (sin q^4))).ne')
  · intro q
    apply (s q).trans
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one q))
  · exact Signed.sine.map (fun x => x^3/max a (x^4))
  · intro q h
    have v := w q h
    dsimp only [H]
    rw [max_eq_right v,←mul_div_assoc,←pow_succ',div_self (p.trans_le v).ne']
  · intro q
    refine (l q).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← sq_abs]
    exact pow_le_pow_of_le_one (abs_nonneg _) (abs_sin_le_one q) (by decide)
  intro q
  exact (l q).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (abs_nonneg _) (by linarith [abs_nonneg (sin q)]) 4) (by positivity))

end

/-! ## Apply the local mask on the selected smooth heat band -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier
open TimeSynthesis (LogBound)
variable {N κ α t q a b C l ε : ℝ} {k J j ℓ : ℕ}
variable {f : Pulse.Profile} {F : Pulse.Family} {m : SlowHeat.Band}
variable {g : ℝ → ℝ} {W U : Coefficient} {X : Field} {A : Correction.Setup}

def canonical (m : SlowHeat.Band) := SlowHeat.smoothBand m.m m.pos

theorem canonical_eq (j : ℕ) (p : 0<j) :
    canonical (SlowHeat.smoothBand j p) = SlowHeat.smoothBand j p := rfl

namespace Cutoff
variable (H : Cutoff F)

/-- The local terms in the uniform argument are needed only on the smooth
band. All physical matching below will take place on that band. -/
def active : Coefficient := by
  classical
  exact fun _ m _ q => if m=canonical m then H.val q else 0

def mask (q : ℝ) := sin q * H.val q
def area : Coefficient := spatial sin * H.active

theorem mask_cont : Continuous H.mask := continuous_sin.mul H.cont

theorem active_eq (i : m=canonical m) (N t q : ℝ) :
    H.active N m t q = H.val q := by
  classical
  exact if_pos i

theorem area_eq (i : m=canonical m) (N t q : ℝ) :
    H.area N m t q = H.mask q := by
  change sin q * H.active N m t q=_
  rw [H.active_eq i]; rfl

theorem area_off (i : m≠canonical m) (N : ℝ) : H.area N m=0 := by
  classical
  funext t q
  simp [area,active,i]

theorem active_bound (k : ℕ) : Coeff k 0 H.active := by
  classical
  refine Coeff.of_acts (A:=H.bound) (Eventually.of_forall fun N m _ => ?_) H.pos
  by_cases v : m=canonical m
  · exact (Acts.space k N H.cont H.size).congr fun t q => (H.active_eq v N t q).symm
  · exact (Acts.space k N (show Continuous (fun _ : ℝ => (0:ℝ)) from continuous_const)
      (B:=H.bound) (fun _ => by simpa using H.pos)).congr fun _ _ => (if_neg v).symm

theorem area_bound (k : ℕ) : Coeff k 0 H.area :=
  (Coeff.sine k).mul (H.active_bound k) (by norm_num)

theorem sign_active (i : m=canonical m) (N : ℝ) : Signed 1 (H.active N m) := by
  rw [show H.active N m=(fun _ q => H.val q) from funext fun t => funext (H.active_eq i N t)]
  exact H.sign

end Cutoff

end

end ProfileConstruction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ProfileConstruction.fast_past
#print axioms MigrationGeometry.Carrier.ProfileConstruction.plain
#print axioms MigrationGeometry.Carrier.ProfileConstruction.weighted
#print axioms MigrationGeometry.Carrier.ProfileConstruction.fast_size
#print axioms MigrationGeometry.Carrier.ProfileConstruction.fast_bound
#print axioms MigrationGeometry.Carrier.ProfileConstruction.pulse_bounds
#print axioms MigrationGeometry.Carrier.ProfileConstruction.weight_past
#print axioms MigrationGeometry.Carrier.ProfileConstruction.weight_fixed
#print axioms MigrationGeometry.Carrier.ProfileConstruction.weight_coeff
#print axioms MigrationGeometry.Carrier.ProfileConstruction.reflect_scale
#print axioms MigrationGeometry.Carrier.ProfileConstruction.fast_sign
#print axioms MigrationGeometry.Carrier.ProfileConstruction.fast_even
#print axioms MigrationGeometry.Carrier.ProfileConstruction.fast_odd
#print axioms MigrationGeometry.Carrier.ProfileConstruction.odd_deriv
#print axioms MigrationGeometry.Carrier.ProfileConstruction.pulse_signs
#print axioms MigrationGeometry.Carrier.ProfileConstruction.physical_support
#print axioms MigrationGeometry.Carrier.ProfileConstruction.cutoff_floor
#print axioms MigrationGeometry.Carrier.ProfileConstruction.cutoff_exists
#print axioms MigrationGeometry.Carrier.ProfileConstruction.canonical_eq
#print axioms MigrationGeometry.Carrier.ProfileConstruction.Cutoff.active_bound
#print axioms MigrationGeometry.Carrier.ProfileConstruction.Cutoff.area_bound
#print axioms MigrationGeometry.Carrier.ProfileConstruction.Cutoff.sign_active
