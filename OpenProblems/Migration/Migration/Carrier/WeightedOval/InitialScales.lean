import Migration.Carrier.WeightedOval.TipGeometry

/-! # Power margins and uniform derivatives of the raised ends -/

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

def resolution (N κ : ℝ) := N^(-(κ/12))
def horizon (N κ : ℝ) := 10*κ*log N

theorem resolution_pos (p : 0<N) (κ : ℝ) : 0<resolution N κ := rpow_pos_of_pos p _

theorem amplitude_eq (p : 0<N) (κ : ℝ) : amplitude N κ=resolution N κ ^ 12 := by
  rw [amplitude,resolution,←rpow_mul_natCast p.le]
  congr 1
  push_cast
  ring

theorem tail_eq (p : 0<N) (κ : ℝ) : N*base N κ=resolution N κ ^ 42 := by
  rw [base,resolution,←rpow_mul_natCast p.le]
  nth_rw 1 [←rpow_one N]
  rw [←rpow_add p]
  congr 1
  push_cast
  ring

theorem decay_eq (p : 0<N) (κ : ℝ) : exp (-horizon N κ/2)=resolution N κ ^ 60 := by
  rw [resolution,←rpow_mul_natCast p.le,rpow_def_of_pos p,horizon]
  congr 1
  push_cast
  ring

theorem resolution_zero (a : 0<κ) : Tendsto (fun N => resolution N κ) atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop (by positivity : 0<κ/12)

theorem time_zero (a : 0<κ) :
    Tendsto (fun N => resolution N κ*horizon N κ) atTop (𝓝 0) := by
  have u := (isLittleO_log_rpow_atTop (by positivity : 0<κ/12)).tendsto_div_nhds_zero.const_mul (10*κ)
  rw [mul_zero] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N h
  dsimp only [resolution,horizon]
  rw [rpow_neg h.le,div_eq_mul_inv]
  ring

end

/-! ## Using the width of the flat lift as the geometric scale -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}

theorem peak_eq (p : 0<N) : Parameters.peak N=Lift.width N^4 := by
  rw [Parameters.peak,Lift.width,←rpow_mul_natCast p.le]
  norm_num

theorem lift_size (h : 1≤N) : Lift.size N≤Lift.width N^4 := by
  rw [←peak_eq (zero_lt_one.trans_le h)]
  exact rpow_le_rpow_of_exponent_le h (by norm_num : -(81/100:ℝ)≤ -(78/100:ℝ))

theorem length_room (h : 1≤N) : 1≤N*Lift.width N^5 := by
  have p := zero_lt_one.trans_le h
  rw [Lift.width,←rpow_mul_natCast p.le]
  nth_rw 1 [←rpow_one N]
  rw [←rpow_add p]
  exact one_le_rpow h (by norm_num)

theorem width_room (h : 1≤N) (b : κ≤1/10000) : Lift.width N≤resolution N κ^100 := by
  rw [Lift.width,resolution,←rpow_mul_natCast (zero_le_one.trans h)]
  apply rpow_le_rpow_of_exponent_le h
  push_cast
  linarith

theorem tip_margin (p : 0<N) (κ : ℝ) :
    resolution N κ^30 * (Lift.rise N/2)^3 * N * Parameters.peak N^2 =
      N^(1/100-5*κ/2) / 8 := by
  rw [resolution,Lift.rise,Parameters.peak,div_pow,←rpow_mul_natCast p.le,
    ←rpow_mul_natCast p.le,←rpow_mul_natCast p.le,mul_div_assoc',div_mul_eq_mul_div,
    div_mul_eq_mul_div,←rpow_add p]
  have t : N^(1/100-5*κ/2) =
      N^(-(κ/12)*(↑(30:ℕ):ℝ)+(19/100)*(↑(3:ℕ):ℝ))*N*N^(-(78/100)*(↑(2:ℕ):ℝ)) := by
    have z (a : ℝ) : N^a*N=N^(a+1) := by rw [rpow_add p,rpow_one]
    rw [z,←rpow_add p]
    congr 1
    push_cast
    ring
  rw [t]
  norm_num

end

/-! ## Uniform inequalities needed at the two ends -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}

structure Scales (N δ T : ℝ) : Prop where
  large : 2≤N
  tiny : Tiny δ
  duration : 0<T
  time : 2560000*δ*T≤1
  decay : exp (-T/2) = δ^60
  width : Lift.width N≤δ^100
  raised : 3≤δ^4*(Lift.rise N/2)
  turns : 15552*12^7 ≤ δ^30*(Lift.rise N/2)^3*N*Parameters.peak N^2

theorem scales_eventually (a : 0<κ) (b : κ≤1/10000) :
    ∀ᶠ N : ℝ in atTop, Scales N (resolution N κ) (horizon N κ) := by
  have m := tendsto_rpow_atTop (by linarith only [b] : (0:ℝ)<1/100-5*κ/2)
  have v := tendsto_rpow_atTop (by linarith only [b] : (0:ℝ)<19/100-κ/3)
  have t := (time_zero a).const_mul 2560000
  have s := (resolution_zero a).const_mul 2560000
  rw [mul_zero] at t s
  filter_upwards [eventually_ge_atTop (2:ℝ),s.eventually (gt_mem_nhds zero_lt_one),
    t.eventually (gt_mem_nhds zero_lt_one),m.eventually (eventually_ge_atTop (8*(15552*12^7))),
    v.eventually (eventually_ge_atTop 6)] with N h e r f y
  have g : 1<N := by linarith
  have p := zero_lt_one.trans g
  refine ⟨h,⟨resolution_pos p _,le_of_lt e⟩,
    mul_pos (by positivity) (log_pos g),?_,decay_eq p _,width_room g.le b,?_,?_⟩
  · rw [mul_assoc]
    exact le_of_lt r
  · rw [resolution,Lift.rise,←rpow_mul_natCast p.le,mul_div_assoc',←rpow_add p,
      show -(κ/12)*(↑(4:ℕ):ℝ)+19/100=19/100-κ/3 by push_cast; ring]
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by norm_num; exact y)
  rw [tip_margin p,le_div_iff₀ (by norm_num : (0:ℝ)<8),mul_comm]
  exact f

end

/-! ## Consequences for products and the angular width -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
namespace Scales
variable (k : Scales N δ T)
include k

theorem pos : 0<N := by linarith only [k.large]
theorem one : 1≤N := by linarith only [k.large]
theorem small : 0<δ := k.tiny.pos
theorem unit : δ≤1 := k.tiny.unit

theorem power {i j : ℕ} (u : j ≤ i) : δ^i≤δ^j :=
  pow_le_pow_of_le_one k.small.le k.unit u

theorem cost {i j : ℕ} (u : j < i) (c : C≤2560000) : C*δ^i≤δ^j := by
  calc
    _ ≤ 2560000*δ^i := mul_le_mul_of_nonneg_right c (pow_nonneg k.small.le _)
    _ ≤ 2560000*δ^(j+1) := mul_le_mul_of_nonneg_left (k.power u) (by norm_num)
    _ ≤ δ^j := by
      rw [pow_succ',←mul_assoc]
      exact mul_le_of_le_one_left (pow_nonneg k.small.le _) k.tiny.small

theorem thin : Lift.width N≤δ := k.width.trans (pow_le_of_le_one k.small.le k.unit (by decide))

theorem room : 1≤N*Lift.width N^5 := length_room k.one

theorem gap : 1≤N*δ^5 :=
  k.room.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Lift.width_pos k.pos).le k.thin _) k.pos.le)

theorem high : 2<δ^4*(Lift.rise N/2) := lt_of_lt_of_le (by norm_num) k.raised

theorem rise : 3≤Lift.rise N/2 := by
  have h : 0<Lift.rise N := rpow_pos_of_pos k.pos _
  exact k.raised.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ k.small.le k.unit))

end Scales

end

/-! ## A uniform bound on two derivatives -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}

def Two (f : ℝ → ℝ) (C : ℝ) :=
  (∀ x, |deriv f x|≤C) ∧ ∀ x, |deriv (deriv f) x|≤C

theorem twice (f : ℝ → ℝ) : iteratedDeriv 2 f=deriv (deriv f) := by
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]

theorem Two.mono (h : Two f C) (i : C≤K) : Two f K :=
  ⟨fun q => (h.1 q).trans i,fun q => (h.2 q).trans i⟩

theorem compact_two (d : ContDiff ℝ ∞ f) (a b : ℝ) : ∃ C : ℝ, 1≤C ∧
    ∀ q∈Icc a b, |deriv f q|≤C ∧ |deriv (deriv f) q|≤C := by
  have u := (contDiff_infty_iff_deriv.mp d).2
  have v := (contDiff_infty_iff_deriv.mp u).2
  obtain ⟨r,i⟩ := (isCompact_Icc (a:=a) (b:=b)).exists_bound_of_continuousOn
    u.continuous.continuousOn
  obtain ⟨s,j⟩ := (isCompact_Icc (a:=a) (b:=b)).exists_bound_of_continuousOn
    v.continuous.continuousOn
  refine ⟨max 1 (max r s),le_max_left ..,fun x hx => ?_⟩
  rw [←Real.norm_eq_abs,←Real.norm_eq_abs]
  exact ⟨(i x hx).trans (le_max_of_le_right (le_max_left ..)),
    (j x hx).trans (le_max_of_le_right (le_max_right ..))⟩

theorem periodic_iter (h : Function.Periodic f b) (j : ℕ) :
    Function.Periodic (iteratedDeriv j f) b := by
  have r : (fun x => f (x+b))=f := funext h
  have u := iteratedDeriv_comp_add_const j f b
  rw [r] at u
  exact fun x => (congrFun u x).symm

theorem periodic_two (d : ContDiff ℝ ∞ f) (h : Function.Periodic f b) (p : 0<b) :
    ∃ C : ℝ, 1≤C ∧ Two f C := by
  obtain ⟨C,c,u⟩ := compact_two d 0 (0+b)
  refine ⟨C,c,fun x => ?_,fun x => ?_⟩
  · obtain ⟨y,k,e⟩ := (periodic_iter h 1).exists_mem_Ico p x 0
    rw [iteratedDeriv_one] at e
    rw [e]
    exact (u _ (Ico_subset_Icc_self k)).1
  obtain ⟨y,k,e⟩ := (periodic_iter h 2).exists_mem_Ico p x 0
  rw [twice] at e
  rw [e]
  exact (u _ (Ico_subset_Icc_self k)).2

end

/-! ## The flat and transition regions of the lift -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}

theorem constant_derivatives (h : f =ᶠ[𝓝 q] fun _ => a) :
    deriv f q=0 ∧ deriv (deriv f) q=0 := by
  have g : deriv f =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    exact hy.deriv_eq.trans (deriv_const ..)
  exact ⟨g.eq_of_nhds,g.deriv_eq.trans (deriv_const ..)⟩

theorem cutoff_two : ∃ C : ℝ, 1≤C ∧ Two Lift.χ C := by
  obtain ⟨C,c,u⟩ := compact_two Lift.χ_smooth 2 3
  have e : 0≤C := zero_le_one.trans c
  have v (x : ℝ) : |deriv Lift.χ x|≤C ∧ |deriv (deriv Lift.χ) x|≤C := by
    rcases lt_or_ge x 2 with h|h
    · obtain ⟨a,b⟩ := constant_derivatives (f:=Lift.χ) (a:=1)
        ((gt_mem_nhds h).mono fun _ j => Lift.plateau (le_of_lt j))
      simpa only [a,b,abs_zero,and_self] using e
    rcases le_or_gt x 3 with j|j
    · exact u _ ⟨h,j⟩
    obtain ⟨a,b⟩ := constant_derivatives (f:=Lift.χ) (a:=0)
      ((lt_mem_nhds j).mono fun _ j => Lift.stop (le_of_lt j))
    simpa only [a,b,abs_zero,and_self] using e
  exact ⟨C,c,fun x => (v x).1,fun x => (v x).2⟩

theorem flat_near (p : 0<ρ) (s : |sin q|≤ρ) (z : ℝ) :
    Lift.height ρ z =ᶠ[𝓝 q] fun _ => z := by
  have f : Lift.argument ρ q<2 := by
    have e : cos q^2 ≤ |cos q| := by
      rw [←sq_abs]
      exact pow_le_of_le_one (abs_nonneg _) (abs_cos_le_one _) (by decide)
    rw [Lift.argument,div_lt_iff₀ (by positivity)]
    have m := pow_le_pow_left₀ (abs_nonneg (sin q)) s 2
    rw [sq_abs] at m
    linarith only [m,e,sin_sq_add_cos_sq q,sq_pos_of_pos p]
  have d : Continuous (Lift.argument ρ) := by unfold Lift.argument; fun_prop
  filter_upwards [(d.tendsto q).eventually (gt_mem_nhds f)] with x hx
  rw [Lift.height,Lift.plateau (show Lift.argument ρ x≤2 from le_of_lt hx),mul_one]

end

/-! ## Bounds under composition with a single cosine chart -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}

def coord (b ρ x : ℝ) := (1-b*cos x)/ρ^2

theorem coord_d (b ρ x : ℝ) :
    HasDerivAt (coord b ρ) (b*sin x/ρ^2) x := by
  unfold coord
  simpa only [mul_neg,neg_neg] using
    ((((hasDerivAt_cos x).const_mul b).const_sub 1).div_const (ρ^2))

theorem on_chart (d : Two Lift.χ C) (r : 0<ρ) (u : ρ≤1) (i : |b|=1)
    (a : 0≤z) (e : z≤ρ^4)
    (h : f =ᶠ[𝓝 q] fun x => z*Lift.χ (coord b ρ x)) :
    |deriv f q|≤C*ρ^2 ∧ |deriv (deriv f) q|≤2*C := by
  have L := (contDiff_infty_iff_deriv.mp Lift.χ_smooth)
  have J := (contDiff_infty_iff_deriv.mp L.2).1
  have w : deriv f =ᶠ[𝓝 q] fun x => z*(deriv Lift.χ (coord b ρ x)*(b*sin x/ρ^2)) := by
    filter_upwards [h.eventuallyEq_nhds] with x hx
    exact hx.deriv_eq.trans ((((L.1 _).hasDerivAt.comp x (coord_d b ρ x)).const_mul z).deriv)
  have t := (((J _).hasDerivAt.comp q (coord_d b ρ q)).mul
    (((hasDerivAt_sin q).const_mul b).div_const (ρ^2))).const_mul z
  have k : 0≤C := (abs_nonneg _).trans (d.1 0)
  have s : |b*sin q/ρ^2|≤1/ρ^2 := by
    rw [abs_div,abs_mul,i,one_mul,abs_of_nonneg (sq_nonneg ρ)]
    gcongr
    exact abs_sin_le_one _
  have v : |b*cos q/ρ^2|≤1/ρ^2 := by
    rw [abs_div,abs_mul,i,one_mul,abs_of_nonneg (sq_nonneg ρ)]
    gcongr
    exact abs_cos_le_one _
  constructor
  · rw [w.eq_of_nhds,abs_mul,abs_mul,abs_of_nonneg a]
    exact (mul_le_mul e (mul_le_mul (d.1 _) s (abs_nonneg _) k) (by positivity)
      (by positivity)).trans_eq (by field_simp)
  rw [w.deriv_eq.trans t.deriv,abs_mul,abs_of_nonneg a]
  refine (mul_le_mul e (abs_add_le ..) (abs_nonneg _) (by positivity)).trans ?_
  simp only [abs_mul,Function.comp_apply]
  calc
    _ ≤ ρ^4*(C*(1/ρ^2)*(1/ρ^2)+C*(1/ρ^2)) := by
      gcongr
      · exact d.2 _
      · exact d.1 _
    _ = C+C*ρ^2 := by field_simp
    _ ≤ 2*C := by linarith only [mul_le_of_le_one_right k (pow_le_one₀ r.le u (n:=2))]

end

/-! ## The lift is flat where the absolute value is singular -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
namespace Scales
variable (k : Scales N δ T)
include k

theorem width_unit : Lift.width N≤1/8 := by linarith only [k.thin,k.tiny.small,k.small]

theorem lift_smooth : ContDiff ℝ ∞ (Lift.initial N) :=
  Lift.smooth (Lift.width_pos k.pos) k.width_unit _

theorem lift_bounds (d : Two Lift.χ C) (q : ℝ) :
    |deriv (Lift.initial N) q|≤C*Lift.width N^2 ∧
    |deriv (deriv (Lift.initial N)) q|≤2*C := by
  have r := Lift.width_pos k.pos
  have t := k.width_unit
  by_cases u : cos q=0
  · have s : 3<Lift.argument (Lift.width N) q := by
      rw [Lift.argument,u,abs_zero,lt_div_iff₀ (by positivity)]
      nlinarith only [r,t]
    have l : Lift.initial N =ᶠ[𝓝 q] fun _ => 0 := by
      have j : Continuous (Lift.argument (Lift.width N)) := by unfold Lift.argument; fun_prop
      filter_upwards [(j.tendsto q).eventually (lt_mem_nhds s)] with x hx
      rw [Lift.initial,Lift.height,Lift.stop (show 3≤Lift.argument (Lift.width N) x from
        le_of_lt hx),mul_zero]
    obtain ⟨a,b⟩ := constant_derivatives l
    have v : 0≤C := (abs_nonneg _).trans (d.1 0)
    rw [a,b,abs_zero]
    exact ⟨by positivity,by positivity⟩
  have i : |Pulse.Fold.side (cos q)|=1 := by unfold Pulse.Fold.side; split <;> norm_num
  apply on_chart d r (k.thin.trans k.unit) i (Lift.size_pos k.pos).le (lift_size k.one)
  filter_upwards [Pulse.Fold.side_locally continuous_cos.continuousAt u] with x hx
  rw [Lift.initial,Lift.height,Lift.argument,coord,←hx,Pulse.Fold.side_abs]

theorem lift_change (d : Two Lift.χ C) (x y : ℝ) :
    |Lift.initial N x - Lift.initial N y| ≤ C*Lift.width N^2*|x-y| :=
  angle_change (fun x => (k.lift_smooth.differentiable (by simp) x).hasDerivAt)
    (fun q => (k.lift_bounds d q).1) x y

end Scales

end

end WeightedOval

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WeightedOval.amplitude_eq
#print axioms MigrationGeometry.Carrier.WeightedOval.tail_eq
#print axioms MigrationGeometry.Carrier.WeightedOval.decay_eq
#print axioms MigrationGeometry.Carrier.WeightedOval.time_zero
#print axioms MigrationGeometry.Carrier.WeightedOval.peak_eq
#print axioms MigrationGeometry.Carrier.WeightedOval.lift_size
#print axioms MigrationGeometry.Carrier.WeightedOval.length_room
#print axioms MigrationGeometry.Carrier.WeightedOval.width_room
#print axioms MigrationGeometry.Carrier.WeightedOval.tip_margin
#print axioms MigrationGeometry.Carrier.WeightedOval.scales_eventually
#print axioms MigrationGeometry.Carrier.WeightedOval.Scales.cost
#print axioms MigrationGeometry.Carrier.WeightedOval.Scales.thin
#print axioms MigrationGeometry.Carrier.WeightedOval.Scales.rise
#print axioms MigrationGeometry.Carrier.WeightedOval.Two.mono
#print axioms MigrationGeometry.Carrier.WeightedOval.compact_two
#print axioms MigrationGeometry.Carrier.WeightedOval.periodic_two
#print axioms MigrationGeometry.Carrier.WeightedOval.constant_derivatives
#print axioms MigrationGeometry.Carrier.WeightedOval.cutoff_two
#print axioms MigrationGeometry.Carrier.WeightedOval.flat_near
#print axioms MigrationGeometry.Carrier.WeightedOval.coord_d
#print axioms MigrationGeometry.Carrier.WeightedOval.on_chart
#print axioms MigrationGeometry.Carrier.WeightedOval.Scales.lift_smooth
#print axioms MigrationGeometry.Carrier.WeightedOval.Scales.lift_bounds
#print axioms MigrationGeometry.Carrier.WeightedOval.Scales.lift_change
