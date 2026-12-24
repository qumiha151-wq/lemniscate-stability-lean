import Migration.Carrier.WeightedOval.InitialScales

/-! # Uniform estimates for the pulse with its exact gain -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WeightedOval

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}

def carrier (F : Pulse.Family) (x : ℝ) := sin x * F.A.shape x

theorem carrier_smooth (F : Pulse.Family) : ContDiff ℝ ∞ (carrier F) :=
  contDiff_sin.mul F.A.shape_smooth

theorem carrier_periodic (F : Pulse.Family) : Function.Periodic (carrier F) (2*π) := by
  intro x
  rw [carrier,carrier,sin_add_two_pi,F.A.periodic x]

theorem carrier_bound (F : Pulse.Family) (x : ℝ) : |carrier F x|≤1 := by
  rw [carrier,F.A.scaled,sin_angle,abs_of_nonneg (mul_nonneg (abs_nonneg _) (F.A.range _).1)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (F.A.range _).2).trans (abs_sin_le_one _)

theorem wave_smooth : ContDiff ℝ ∞ initialShape := by unfold initialShape; fun_prop

theorem wave_period : Function.Periodic initialShape (2*π) := by
  intro x
  rw [initialShape,initialShape,cos_add_two_pi,cos_two_mul,cos_two_mul,cos_add_two_pi]

theorem wave_bound (x : ℝ) : |initialShape x|≤2 := by
  unfold initialShape
  exact (abs_sub ..).trans (by linarith only [abs_cos_le_one x,abs_cos_le_one (2*x)])

theorem support_weight (F : Pulse.Family) :
    ∃ C : ℝ, ∀ x, angle x∈F.A.K → 1≤C*|sin x|^2 := by
  obtain ⟨x,i,_⟩ := F.A.active
  obtain ⟨y,j,k⟩ := F.A.compact.exists_isMinOn ⟨x,i⟩ continuous_sin.continuousOn
  have m := F.A.inside j
  have p := sin_pos_of_pos_of_lt_pi m.1 (by linarith [pi_pos,m.2])
  refine ⟨1/(sin y)^2,fun q h => ?_⟩
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul,←sin_angle]
  exact pow_le_pow_left₀ p.le (k h) _

end

/-! ## Derivatives of the exact gain on all periods -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}

theorem slow_bound (F : Pulse.Family) (j : ℕ) :
    ∃ C : ℝ, ∀ l : ℝ, |l|≤F.ε → |l|≤1 →
      ∀ q, |iteratedDeriv j (F.gain l) q| ≤ C := by
  obtain ⟨C,c,h⟩ := Background.gain_size F j
  refine ⟨C,fun l a b q => ?_⟩
  have k := periodic_iter (F.switch_symm l).1.period j
  obtain ⟨x,g,e⟩ := k.exists_mem_Ico pi_pos q (-(π/2))
  rw [e]
  exact (h l a _ ⟨g.1,by linarith [g.2]⟩).trans
    (mul_le_of_le_one_right c.le (pow_le_one₀ (abs_nonneg _) b))

theorem slow_two (F : Pulse.Family) :
    ∃ C, ∀ l : ℝ, |l|≤F.ε → |l|≤1 → Two (F.gain l) C := by
  obtain ⟨B,h⟩ := slow_bound F 1
  obtain ⟨D,k⟩ := slow_bound F 2
  simp only [iteratedDeriv_one] at h
  simp only [twice] at k
  exact ⟨max B D,fun l a b => ⟨fun q => (h l a b q).trans (le_max_left ..),
    fun q => (k l a b q).trans (le_max_right ..)⟩⟩

end

/-! ## A common constant independent of amplitude and frequency -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}

structure Profiles (F : Pulse.Family) (C : ℝ) : Prop where
  one : 1≤C
  lift : Two Lift.χ C
  envelope : Two F.A.shape C
  product : Two (carrier F) C
  wave : Two initialShape C
  support : ∀ x, angle x∈F.A.K → 1≤C*|sin x|^2
  slow : ∀ l : ℝ, |l|≤F.ε → |l|≤1 → Two (F.gain l) C
  fifth : ∀ l : ℝ, |l|≤F.ε → ∀ x, |F.gain l x-l^3/6*F.A.weight x| ≤ C*|l|^5

theorem profiles (F : Pulse.Family) : ∀ᶠ C in atTop, Profiles F C := by
  obtain ⟨L,_,i⟩ := cutoff_two
  obtain ⟨D,_,j⟩ := periodic_two F.A.shape_smooth F.A.periodic (by positivity)
  obtain ⟨P,_,k⟩ := periodic_two (carrier_smooth F) (carrier_periodic F) (by positivity)
  obtain ⟨W,_,v⟩ := periodic_two wave_smooth wave_period (by positivity)
  obtain ⟨S,a⟩ := support_weight F
  obtain ⟨R,b⟩ := slow_two F
  obtain ⟨B,_,t⟩ := F.fifth 0
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop L,eventually_ge_atTop D,
    eventually_ge_atTop P,eventually_ge_atTop W,eventually_ge_atTop S,
    eventually_ge_atTop R,eventually_ge_atTop B] with C c d e f g h m n
  refine ⟨c,i.mono d,j.mono e,k.mono f,v.mono g,fun q s => (a q s).trans ?_,
    fun l p u => (b l p u).mono m,fun l p x => ?_⟩
  · exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  simpa only [iteratedDeriv_zero] using
    (t l p x).trans (mul_le_mul_of_nonneg_right n (by positivity))

end

/-! ## The oscillatory part of the physical height -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}

def packet (F : Pulse.Family) (N l x : ℝ) :=
  F.gain l x/(2*N) + l/N*(carrier F x*initialShape (N*x))

theorem packet_eq (F : Pulse.Family) (N l x : ℝ) :
    packet F N l x = F.gain l x/(2*N) + Background.ripple F N l x := by
  rw [packet,Background.ripple,carrier]
  ring

theorem packet_smooth (a : |l|≤F.ε) (N : ℝ) : ContDiff ℝ ∞ (packet F N l) := by
  have h := F.gain_smooth a
  have u := carrier_smooth F
  have w := wave_smooth
  unfold packet
  fun_prop

theorem packet_away (h : angle q∉F.A.K) (N l : ℝ) :
    packet F N l =ᶠ[𝓝 q] fun _ => 0 := by
  filter_upwards [F.A.absent h] with x hx
  rw [packet,(F.absent hx l N 0).2.2.1,carrier,F.A.scaled,F.A.off _ hx]
  ring

theorem packet_first (a : |l|≤F.ε) (N x : ℝ) :
    deriv (packet F N l) x = deriv (F.gain l) x/(2*N) +
      l/N*(deriv (carrier F) x*initialShape (N*x)+
        carrier F x*(deriv initialShape (N*x)*N)) := by
  have g := ((F.gain_smooth a).differentiable (by simp) x).hasDerivAt
  have v := ((carrier_smooth F).differentiable (by simp) x).hasDerivAt
  have w := (wave_smooth.differentiable (by simp) (N*x)).hasDerivAt
  have k : HasDerivAt (fun y => N*y) N x := by simpa using (hasDerivAt_id' x).const_mul N
  exact ((g.div_const (2*N)).add ((v.mul (w.comp x k)).const_mul (l/N))).deriv

theorem packet_second (a : |l|≤F.ε) (N x : ℝ) :
    deriv (deriv (packet F N l)) x = deriv (deriv (F.gain l)) x/(2*N) +
      l/N*(deriv (deriv (carrier F)) x*initialShape (N*x)+
        deriv (carrier F) x*(deriv initialShape (N*x)*N)+
        (deriv (carrier F) x*(deriv initialShape (N*x)*N)+
        carrier F x*(deriv (deriv initialShape) (N*x)*N*N))) := by
  rw [show deriv (packet F N l) = _ from funext (packet_first a N)]
  have g := (contDiff_infty_iff_deriv.mp (F.gain_smooth a)).2
  have v := contDiff_infty_iff_deriv.mp (carrier_smooth F)
  have w := contDiff_infty_iff_deriv.mp wave_smooth
  have k : HasDerivAt (fun y => N*y) N x := by simpa using (hasDerivAt_id' x).const_mul N
  have b := ((v.2.differentiable (by simp) x).hasDerivAt).mul
    ((w.1 (N*x)).hasDerivAt.comp x k)
  have c := (v.1 x).hasDerivAt.mul
    (((w.2.differentiable (by simp) (N*x)).hasDerivAt.comp x k).mul_const N)
  exact (((g.differentiable (by simp) x).hasDerivAt.div_const (2*N)).add
    ((b.add c).const_mul (l/N))).deriv

end

/-! ## Isolating the only high-frequency contribution to the slope -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}
namespace Profiles
variable (h : Profiles F C)
include h

theorem pos : 0<C := zero_lt_one.trans_le h.one

theorem leading (i : 0≤l) (N x : ℝ) :
    |l*carrier F x*deriv initialShape (N*x)| ≤ C*l := by
  rw [abs_mul,abs_mul,abs_of_nonneg i,mul_comm C]
  exact mul_le_mul (mul_le_of_le_one_right i (carrier_bound F _))
    (h.wave.1 _) (abs_nonneg _) i

theorem slope_error (p : 0<N) (a : |l|≤F.ε) (u : |l|≤1) (x : ℝ) :
    |deriv (packet F N l) x - l*carrier F x*deriv initialShape (N*x)| ≤ 3*C/N := by
  have t : deriv (packet F N l) x - l*carrier F x*deriv initialShape (N*x) =
      deriv (F.gain l) x/(2*N) + l/N*(deriv (carrier F) x*initialShape (N*x)) := by
    rw [packet_first a]
    field_simp
    ring
  have c := h.pos
  rw [t]
  apply (abs_add_le ..).trans
  simp only [abs_div,abs_mul,abs_of_pos p,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ C/(2*N)+1/N*(C*2) := by
      gcongr
      · exact (h.slow l a u).1 _
      · exact h.product.1 _
      · exact wave_bound _
    _ ≤ 3*C/N := by field_simp; linarith

theorem slope (p : 0<N) (a : |l|≤F.ε) (u : |l|≤1) (i : 0≤l) (b : 1≤N*l) (x : ℝ) :
    |deriv (packet F N l) x| ≤ 4*C*l := by
  have r := (abs_sub_abs_le_abs_sub _ _).trans (h.slope_error p a u x)
  have y : 3*C/N≤3*C*l := by
    rw [div_le_iff₀ p]
    have c := h.pos
    linear_combination 3*C*b
  linarith only [r,y,h.leading i N x]

end Profiles

end

/-! ## A uniform second derivative bound for the exact packet -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}
namespace Profiles
variable (h : Profiles F C)
include h

theorem second (m : 1≤N) (a : |l|≤F.ε) (u : |l|≤1) (i : 0≤l) (b : 1≤N*l) (x : ℝ) :
    |deriv (deriv (packet F N l)) x| ≤ 6*C^2*N*l := by
  have p := zero_lt_one.trans_le m
  have k := h.pos
  have g := h.one
  have o : C/(2*N)≤C^2*N*l := by
    calc
      _ ≤ C := div_le_self k.le (by linarith)
      _ ≤ C^2 := le_self_pow₀ g (by decide)
      _ ≤ _ := by rw [mul_assoc]; exact le_mul_of_one_le_right (sq_nonneg _) b
  have j : C*(C*N)≤C^2*N^2 := by
    rw [←mul_assoc,←sq]
    gcongr
    exact le_self_pow₀ m (by decide)
  have r : C*N*N≤C^2*N^2 := by
    rw [mul_assoc,←sq]
    gcongr
    exact le_self_pow₀ g (by decide)
  have t : C≤C^2*N^2 :=
    (le_self_pow₀ g (by decide : 2≠0)).trans
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ m))
  rw [packet_second a]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_div,abs_div,abs_mul,abs_of_pos p,abs_of_nonneg i,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ C/(2*N)+l/N*((C*2+C*(C*N))+(C*(C*N)+1*(C*N*N))) := by
      gcongr
      · exact (h.slow l a u).2 _
      apply (abs_add_le ..).trans
      apply add_le_add ((abs_add_le ..).trans ?_) ((abs_add_le ..).trans ?_) <;>
        simp only [abs_mul,abs_of_pos p] <;> gcongr
      · exact h.product.2 _
      · exact wave_bound _
      · exact h.product.1 _
      · exact h.wave.1 _
      · exact h.product.1 _
      · exact h.wave.1 _
      · exact carrier_bound _ _
      · exact h.wave.2 _
    _ ≤ C^2*N*l + l/N*(5*C^2*N^2) := by
      exact add_le_add o (mul_le_mul_of_nonneg_left (by linarith only [j,r,t]) (by positivity))
    _ = _ := by field_simp; ring

end Profiles

end

/-! ## Making the geometric and pulse bounds simultaneous -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}

/-- All constants are fixed before taking the large-frequency limit. -/
structure Budget (F : Pulse.Family) (C N δ T : ℝ) : Prop where
  geom : Scales N δ T
  profile : Profiles F C
  price : 10000*C^6*δ≤1
  floor : 5*δ≤F.A.m₀/24
  gain : |δ^12|≤F.ε

theorem budget_eventually (h : Profiles F C) (a : 0<κ) (b : κ≤1/10000) :
    ∀ᶠ N : ℝ in atTop, Budget F C N (resolution N κ) (horizon N κ) := by
  have u := (resolution_zero a).const_mul (10000*C^6)
  have v := (resolution_zero a).const_mul 5
  rw [mul_zero] at u v
  have m := F.A.mean_pos
  filter_upwards [scales_eventually a b,Background.eventually_window F a b,
    u.eventually (gt_mem_nhds zero_lt_one),
    v.eventually (gt_mem_nhds (by positivity : 0<F.A.m₀/24))] with N k w i j
  exact ⟨k,h,le_of_lt i,le_of_lt j,by rw [←amplitude_eq k.pos]; exact w.gain⟩

namespace Budget
variable (h : Budget F C N δ T)
include h

theorem small : 0<δ := h.geom.small
theorem one : 1≤C := h.profile.one
theorem pos : 0<C := h.profile.pos
theorem large : 0<N := h.geom.pos
theorem unit : |δ^12|≤1 := by
  rw [abs_of_nonneg (pow_nonneg h.small.le _)]
  exact pow_le_one₀ h.small.le h.geom.unit

theorem cost : 10000*C*δ≤1 := by
  have k := h.small
  apply le_trans _ h.price
  gcongr
  exact le_self_pow₀ h.one (by decide)

theorem quiet (i : |sin x|≤2*δ) : angle x∉F.A.K := by
  intro f
  have c := h.pos
  have g := h.small
  have p := (h.profile.support _ f).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) i 2) c.le)
  nlinarith only [p,h.cost,mul_le_of_le_one_right (by positivity : 0≤C*δ) h.geom.unit,
    mul_pos c g]

theorem frequency : 1≤N*δ^12 := by
  have k := h.geom
  refine k.room.trans (mul_le_mul_of_nonneg_left ?_ h.large.le)
  exact (pow_le_of_le_one (Lift.width_pos h.large).le (k.thin.trans k.unit)
    (by decide : 5≠0)).trans (k.width.trans (k.power (by decide)))

theorem curvature : (20*C^3*δ^12)^2 ≤ δ^23 := by
  have s := h.small
  have c : 400*C^6*δ ≤ 1 := by
    apply le_trans _ h.price
    gcongr
    norm_num
  linear_combination δ^23 * c

end Budget

end

end WeightedOval

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WeightedOval.carrier_bound
#print axioms MigrationGeometry.Carrier.WeightedOval.wave_bound
#print axioms MigrationGeometry.Carrier.WeightedOval.support_weight
#print axioms MigrationGeometry.Carrier.WeightedOval.slow_bound
#print axioms MigrationGeometry.Carrier.WeightedOval.slow_two
#print axioms MigrationGeometry.Carrier.WeightedOval.profiles
#print axioms MigrationGeometry.Carrier.WeightedOval.packet_away
#print axioms MigrationGeometry.Carrier.WeightedOval.packet_first
#print axioms MigrationGeometry.Carrier.WeightedOval.packet_second
#print axioms MigrationGeometry.Carrier.WeightedOval.Profiles.slope_error
#print axioms MigrationGeometry.Carrier.WeightedOval.Profiles.slope
#print axioms MigrationGeometry.Carrier.WeightedOval.Profiles.second
#print axioms MigrationGeometry.Carrier.WeightedOval.budget_eventually
#print axioms MigrationGeometry.Carrier.WeightedOval.Budget.cost
#print axioms MigrationGeometry.Carrier.WeightedOval.Budget.quiet
#print axioms MigrationGeometry.Carrier.WeightedOval.Budget.frequency
#print axioms MigrationGeometry.Carrier.WeightedOval.Budget.curvature
