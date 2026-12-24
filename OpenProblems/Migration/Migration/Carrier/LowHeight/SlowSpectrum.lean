import Migration.Carrier.LowHeight.PeriodicSolver

/-! # Continuous scalar inversion with a single extra temporal moment for all low data -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LowHeight

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {Y Z : ℝ → ℂ}
variable {H : ℝ → ℝ → ℂ} {F : ℝ → BC}

theorem section_family (a : ∀ η, Parity σ (U η))
    (b : Continuous (Function.uncurry U)) :
    ∃ F : ℝ → BC, Continuous F ∧ ∀ η, ⇑(F η)=U η := by
  have e (η : ℝ) : Continuous (U η) := b.comp (continuous_const.prodMk continuous_id)
  choose A _ h using fun η => Chart.data_bound (a η) (e η)
  let F (η : ℝ) := BoundedContinuousFunction.ofNormedAddCommGroup (U η) (e η) (A η) (h η)
  exact ⟨F,section_norm F (fun η => (a η).per) b,fun _ => rfl⟩

def distanceBound (F : ℝ → BC) (A η ξ : ℝ) :=
  132*(‖F η-F ξ‖+‖frequency ξ-frequency η‖*A)

theorem difference_bound (v : Input U) (e : ∀ η, ⇑(F η)=U η)
    (p : 0≤A) (b : ∀ q, ‖ordinate U ξ q‖≤A) (η q : ℝ) :
    ‖ordinate U η q-ordinate U ξ q‖+‖slope U η q-slope U ξ q‖ ≤ distanceBound F A η ξ := by
  have y := ((v.solves η).difference (v.solves ξ)).constant_bound
    (by positivity : 0≤‖F η-F ξ‖+‖frequency ξ-frequency η‖*A)
  have d (x : ℝ) : ‖U η x-U ξ x+(frequency ξ-frequency η)*ordinate U ξ x‖ ≤
       ‖F η-F ξ‖+‖frequency ξ-frequency η‖*A := by
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [←e,←e]
      exact (F η-F ξ).norm_coe_le_norm x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (b x) (norm_nonneg _)
  exact (add_le_add_left (le_mul_of_one_le_left (norm_nonneg _) (μ_ge_one η)) _).trans (y d q)

theorem joint_by_distance (b : Continuous F)
    (v : ∀ ξ, Continuous (H ξ))
    (h : ∀ ξ, ∃ A, ∀ η q, ‖H η q-H ξ q‖≤distanceBound F A η ξ) :
    Continuous (Function.uncurry H) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨A,e⟩ := h p.1
  let V (x : ℝ × ℝ) := distanceBound F A x.1 p.1+‖H p.1 x.2-H p.1 p.2‖
  have y : Continuous V := by
    unfold V distanceBound
    have z := v p.1
    have g := frequency_cont
    fun_prop
  have z : Tendsto V (𝓝 p) (𝓝 0) := by
    have k : V p=0 := by simp [V,distanceBound]
    exact k ▸ (y.tendsto p)
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun x => norm_nonneg _) _ z
  intro x
  exact (norm_sub_le_norm_sub_add_norm_sub _ (H p.1 x.2) _).trans
    (add_le_add_left (e x.1 x.2) _)

theorem Input.continuous (v : Input U) :
    Continuous (Function.uncurry (ordinate U)) ∧ Continuous (Function.uncurry (slope U)) := by
  obtain ⟨F,b,e⟩ := section_family v.parity v.joint
  have f (ξ : ℝ) := Chart.data_bound ((v.solves ξ).parity (v.parity ξ)).1 (v.solves ξ).cy
  refine ⟨joint_by_distance b (fun ξ => (v.solves ξ).cy) ?_,
    joint_by_distance b (fun ξ => (v.solves ξ).cz) ?_⟩
  · intro ξ
    obtain ⟨A,p,h⟩ := f ξ
    exact ⟨A,fun η q => (le_add_of_nonneg_right (norm_nonneg _)).trans
      (difference_bound v e p h η q)⟩
  intro ξ
  obtain ⟨A,p,h⟩ := f ξ
  exact ⟨A,fun η q => (le_add_of_nonneg_left (norm_nonneg _)).trans
    (difference_bound v e p h η q)⟩

end

/-! ## One extra temporal moment retained through low-frequency assembly -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}

def buffer (N ξ : ℝ) := 1+|ξ|/cutoff N
def slow (ℓ k : ℕ) (N ξ : ℝ) := TimeAlgebra.weight ℓ k N ξ / buffer N ξ

theorem buffer_ge (n : 1≤N) (ξ : ℝ) : 1≤buffer N ξ :=
  le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (cutoff_pos n).le)

theorem buffer_pos (n : 1≤N) (ξ : ℝ) : 0<buffer N ξ := zero_lt_one.trans_le (buffer_ge n ξ)

theorem buffer_small (n : 1≤N) (h : |ξ|≤2*cutoff N) : buffer N ξ ≤ 3 := by
  unfold buffer
  linarith [(div_le_iff₀ (cutoff_pos n)).mpr h]

theorem buffer_time (n : 1≤N) (ξ : ℝ) : 1+|ξ|≤cutoff N * buffer N ξ := by
  rw [buffer,mul_add,mul_one,mul_div_cancel₀ _ (cutoff_pos n).ne']
  exact add_le_add_left ((width_ge n).trans (width_cut n)) _

theorem buffer_shift (n : 1≤N) (ζ η : ℝ) :
    buffer N (ζ+η)≤penalty N ζ * buffer N η := by
  have p := cutoff_pos n
  have v := (div_le_div_of_nonneg_left (abs_nonneg ζ) (width_pos n) (width_cut n))
  have y : 0≤|η|/cutoff N := by positivity
  unfold buffer penalty
  have z := div_le_div_of_nonneg_right (abs_add_le ζ η) p.le
  rw [add_div] at z
  linarith only [z,v,mul_nonneg (div_nonneg (abs_nonneg ζ) (width_pos n).le) y]

theorem slow_pos (n : 1≤N) (ℓ k : ℕ) (ξ : ℝ) : 0<slow ℓ k N ξ :=
  div_pos (TimeAlgebra.weight_pos _ _ _ _) (buffer_pos n _)

theorem slow_le (n : 1≤N) (ℓ k : ℕ) (ξ : ℝ) : slow ℓ k N ξ≤TimeAlgebra.weight ℓ k N ξ :=
  div_le_self (TimeAlgebra.weight_pos _ _ _ _).le (buffer_ge n ξ)

theorem slow_env (n : 1≤N) (ℓ k : ℕ) : Envelope (slow ℓ k N) := by
  have b : Continuous (buffer N) := by unfold buffer; fun_prop
  exact ⟨(weighted_env _ _ _).cont.div b (fun η => (buffer_pos n η).ne'),slow_pos n _ _⟩

theorem slow_int (n : 2≤N) (e : 2≤k) (r : ℓ≤2) : Integrable (slow ℓ k N) := by
  have p : 1≤N := by linarith
  apply (TimeAlgebra.weight_integrable n e r).mono' (slow_env p ℓ k).cont.aestronglyMeasurable
  exact Eventually.of_forall fun η => by
    rw [Real.norm_eq_abs,abs_of_pos (slow_pos p _ _ _)]
    exact slow_le p _ _ _

theorem slow_one (n : 1≤N) (e : ℓ≤2) (k : ℕ) (ξ : ℝ) : slow ℓ k N ξ≤1 :=
  (slow_le n _ _ _).trans (TimeAlgebra.weight_le_one e _ _ _)

theorem slow_time (n : 1≤N) (ℓ k : ℕ) (ξ : ℝ) :
    (1+|ξ|)*slow ℓ k N ξ≤cutoff N*TimeAlgebra.weight ℓ k N ξ := by
  apply (mul_le_mul_of_nonneg_right (buffer_time n _) (slow_pos n _ _ _).le).trans_eq
  rw [slow,mul_assoc,mul_div_cancel₀ _ (buffer_pos n ξ).ne']

theorem narrow (n : 1≤N) (k : ℕ) (ξ : ℝ) :
    low N (envelope k N) ξ ≤ 3*slow 0 k N ξ := by
  unfold low
  split
  next e =>
    rw [slow,TimeAlgebra.weight_zero,← mul_div_assoc,le_div_iff₀ (buffer_pos n ξ),mul_comm]
    exact mul_le_mul_of_nonneg_right (buffer_small n e) (envelope_pos _ _ _).le
  exact mul_nonneg (by norm_num) (slow_pos n _ _ _).le

end

/-! ## Preserving a full extra temporal moment through moving synthesis -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}

theorem slow_mix (n : 2≤N) (a : 1≤k) (j : ℓ≤2) (p : 0≤B) (y : 1≤C) (r : k+49≤J)
    (b : ∀ η, Decay J (B*slow ℓ k N η) (C*speed N) (T η)) (ξ : ℝ) :
    ‖mix T ξ‖ ≤ TimeAlgebra.factor k N * (expense (1+k) C*B) * slow ℓ k N ξ := by
  have g : 1≤N := by linarith
  let Z (η ζ : ℝ) := (buffer N (ζ+η):ℂ)*T η ζ
  have z : mix Z ξ=(buffer N ξ:ℂ)*mix T ξ := by
    simp only [mix,Z,sub_add_cancel,integral_const_mul]
    ring
  rw [slow,←mul_div_assoc,le_div_iff₀ (buffer_pos g _),mul_comm]
  have d : ‖mix Z ξ‖=buffer N ξ*‖mix T ξ‖ := by
    rw [z,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (buffer_pos g _)]
  rw [←d]
  apply weighted_mix n a j (mul_nonneg (expense_pos y _).le p)
  intro η ζ
  have m := (b η).weighted (k:=k) (r:=1) g y (by omega) ζ
  rw [pow_one] at m
  unfold Z
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (buffer_pos g _)]
  apply (mul_le_mul_of_nonneg_right (buffer_shift g _ _) (norm_nonneg _)).trans
  rw [mul_comm (penalty _ _),mul_assoc]
  apply (mul_le_mul_of_nonneg_left m (buffer_pos g _).le).trans_eq
  unfold slow
  have := buffer_pos g η
  field_simp

def transfer (J k : ℕ) (N B : ℝ) (c : ℕ → ℝ) (A S : ℝ) :=
  A+TimeAlgebra.factor k N*(expense (1+k) (rate J (cap J c))*spread J N B c A S)

theorem transfer_linear (J k : ℕ) (N B : ℝ) (c : ℕ → ℝ) (A S K : ℝ) :
    transfer J k N B c (A*K) S=transfer J k N B c A S*K := by
  rw [transfer,transfer,spread_linear]
  ring

theorem transfer_log (a : LogBound X) (s : LogBound Y) (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) :
    LogBound (fun N => transfer J k N B c (X N) (Y N)) :=
  a.add ((LogBound.factor_bound k).mul
    ((LogBound.const (expense_pos (rate_one (cap_one J c) J) _).le).mul
      (LogBound.spread_bound a s p J c)))

theorem slow_sweep (h : Slices N A S (slow ℓ k N) G) (n : 2≤N) (a : 2≤k)
    (r : k+49≤J) (v : SlowHeat.Parameters.Control J N B c d l) (j : ℓ≤2) :
    Swept d l G (transfer J k N B c A S) (slow ℓ k N) := by
  have b : 1≤N := by linarith
  have y := slow_one b j k
  apply h.combine n (by omega) v y (slow_int n a j)
  intro ξ q
  have u := h.packets b (by omega) v y q
  rw [transfer,add_mul]
  apply (norm_add_le _ _).trans
  exact add_le_add (u.tail ξ)
    (slow_mix n (by omega) j (spread_nonneg b v h.scale h.size)
      (rate_one (cap_one J c) J) r u.decay ξ)

end

/-! ## Sharp scalar output profiles for an arbitrary integrable envelope -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}

structure Peak (δ : ℝ) (X : ℝ → ℝ) (K : ℝ) (U : ℝ → ℝ → ℂ) : Prop extends Input U where
  size : 0≤K
  bound : ∀ η q, ‖U η q‖≤K*X η*(μ η+1/R δ q)

theorem mu_div_le (e : μ η*‖σ‖+‖a‖≤A*K) :
    ‖σ‖≤A*(K/μ η) ∧ ‖a‖≤A*K := by
  rw [←mul_div_assoc,le_div_iff₀ (μ_pos _),mul_comm ‖σ‖]
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans e,
    (le_add_of_nonneg_left (mul_nonneg (μ_pos _).le (norm_nonneg _))).trans e⟩

theorem Peak.profile (v : Peak δ X K U) (p : 0<δ) (r : δ≤1/2) (m : ∀ η, 0≤X η) :
    let A := 560*Peaks.cost δ*K
    Profile 1 (fun η => X η/μ η) A (ordinate U) ∧
    Profile (-1) X A (slope U) := by
  have h (η q : ℝ) := (v.solves η).estimate p r (mul_nonneg v.size (m η)) (v.bound η) q
  have e (η q : ℝ) := mu_div_le (η:=η) (σ:=ordinate U η q) (a:=slope U η q)
    (A:=560*Peaks.cost δ*K) (K:=X η) (by rw [mul_assoc]; exact h η q)
  obtain ⟨a,b⟩ := v.toInput.continuous
  exact ⟨⟨a,fun η => ((v.solves η).parity (v.parity η)).1,fun η q => (e η q).1⟩,
    b,fun η => ((v.solves η).parity (v.parity η)).2,fun η q => (e η q).2⟩

end

end LowHeight

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LowHeight.section_family
#print axioms MigrationGeometry.Carrier.LowHeight.difference_bound
#print axioms MigrationGeometry.Carrier.LowHeight.joint_by_distance
#print axioms MigrationGeometry.Carrier.LowHeight.Input.continuous
#print axioms MigrationGeometry.Carrier.LowHeight.buffer_shift
#print axioms MigrationGeometry.Carrier.LowHeight.slow_int
#print axioms MigrationGeometry.Carrier.LowHeight.slow_time
#print axioms MigrationGeometry.Carrier.LowHeight.narrow
#print axioms MigrationGeometry.Carrier.LowHeight.slow_mix
#print axioms MigrationGeometry.Carrier.LowHeight.transfer_log
#print axioms MigrationGeometry.Carrier.LowHeight.slow_sweep
#print axioms MigrationGeometry.Carrier.LowHeight.Peak.profile
