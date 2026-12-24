import Migration.Carrier.WeightedOval.PacketEstimates

/-! # The initial integral bounds for the matched oval and a local criterion -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WeightedOval

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open MatchedFlow MaterialPhase
variable {n : ℕ} {F : Pulse.Family} {H : ℝ → ℝ} {Z : ℝ → ℝ → ℂ}
open EvenHeat

structure Outline (γ : ℝ → ℂ) (F : Pulse.Family) (C N δ T z : ℝ)
    (f g : ℝ → ℝ) : Prop where
  limits : Budget F C N δ T
  height : Height γ N f
  rise : 5*δ^37<N*z
  error : TailBound g (δ^42/N) (Parameters.peak N)
  trace : ∀ q, f q=z+packet F N (δ^12) q+Lift.initial N q+g q

variable (h : Start F κ n S H G Z)
include h

theorem outline (j : Budget F C n (resolution n κ) (horizon n κ)) :
    Outline (zoom n (oval H)) F C n (resolution n κ) (horizon n κ)
      (Background.shift F n (amplitude n κ)) H
      (tail S (base n κ) (Parameters.peak n) G) := by
  have p := j.large
  have i := j.small
  refine ⟨j,start_height h,?_,?_,?_⟩
  · have a := mul_lt_mul_of_pos_left h.shape.lower_shift p
    rw [amplitude_eq p] at a ⊢
    apply lt_of_le_of_lt _ a
    have t := mul_le_mul_of_nonneg_left j.floor (pow_pos i 36).le
    convert t using 1
    · ring
    field_simp
  · rw [←tail_eq p, mul_div_cancel_left₀ _ p.ne']
    exact start_tail h
  intro q
  rw [h.shape.trace q,←amplitude_eq p,packet_eq,tail]
  ring

end

/-! ## The elevated tips cannot enter a relevant observation disk -/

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
namespace Outline
variable (h : Outline γ F C N δ T z f g)
include h

theorem rest (q : ℝ) : N*|g q|≤6*δ^42 := by
  have p := h.limits.large
  exact (mul_le_mul_of_nonneg_left (h.error.small q) p.le).trans_eq (by field_simp)

theorem tip (i : |sin q|≤Lift.width N) :
    f =ᶠ[𝓝 q] fun x => (z+Lift.size N)+g x := by
  have k := h.limits
  have s := k.quiet (i.trans (k.geom.thin.trans (by linarith only [k.small])))
  filter_upwards [flat_near (Lift.width_pos k.large) i (Lift.size N),
    packet_away s N (δ^12)] with x u v
  rw [h.trace,v,Lift.initial,u,add_zero]

theorem raised (i : |sin q|≤Lift.width N) : Lift.rise N/2 ≤ N*f q := by
  have k := h.limits
  have p := k.large
  have s := k.small
  have l : N * Lift.size N = Lift.rise N := by
    rw [Lift.size_eq p,mul_div_cancel₀ _ p.ne']
  have u : 6*δ^42 ≤ 1 := by
    simpa only [pow_zero] using k.geom.cost (by decide : 0<42) (by norm_num : (6:ℝ)≤2560000)
  have a := (mul_le_mul_of_nonneg_left (neg_le_abs (g q)) p.le).trans ((h.rest q).trans u)
  have j := (h.tip i).eq_of_nhds
  rw [j]
  linarith only [l,k.geom.rise,h.rise,a,pow_pos s 37]

theorem cap (i : |sin q|≤Lift.width N) : Cap γ δ (Parameters.peak N) q :=
  h.height.constant_cap (peak_pos h.limits.large) h.error h.limits.geom.high.le
    (h.raised i) h.limits.geom.turns (h.tip i)

theorem outside (k : p.im≤0) (e : δ^4*‖γ q-p‖≤2) : Lift.width N < |sin q| := by
  by_contra! a
  have g : N*f q ≤ ‖γ q-p‖ := by
    rw [←h.height.imag]
    apply le_trans _ ((le_abs_self _).trans (Complex.abs_im_le_norm (γ q-p)))
    rw [Complex.sub_im]
    linarith
  exact h.limits.geom.high.not_ge ((mul_le_mul_of_nonneg_left
    ((h.raised a).trans g) (by positivity : 0≤δ^4)).trans e)

end Outline

end

/-! ## Splitting derivatives into wave, lift and remainder -/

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
namespace Outline
variable (h : Outline γ F C N δ T z f g)
include h

theorem first (x : ℝ) :
    deriv f x = deriv (packet F N (δ^12)) x+deriv (Lift.initial N) x+deriv g x := by
  have u := ((packet_smooth h.limits.gain N).differentiable (by simp) x).hasDerivAt
  have d := (h.limits.geom.lift_smooth.differentiable (by simp) x).hasDerivAt
  have e := (h.error.smooth.differentiable (by simp) x).hasDerivAt
  rw [show f = _ from funext h.trace]
  exact (((u.const_add z).add d).add e).deriv

theorem second (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv (packet F N (δ^12))) x+
      deriv (deriv (Lift.initial N)) x+iteratedDeriv 2 g x := by
  have u := (contDiff_infty_iff_deriv.mp (packet_smooth h.limits.gain N)).2
  have d := (contDiff_infty_iff_deriv.mp h.limits.geom.lift_smooth).2
  have e := (contDiff_infty_iff_deriv.mp h.error.smooth).2
  rw [twice,twice,show deriv f = _ from funext h.first]
  exact ((((u.differentiable (by simp) x).hasDerivAt).add
    (d.differentiable (by simp) x).hasDerivAt).add
    (e.differentiable (by simp) x).hasDerivAt).deriv

theorem slow_slope (x : ℝ) :
    |deriv f x - deriv (packet F N (δ^12)) x| ≤ 4*C*Lift.width N^2 := by
  have k := h.limits
  have v := Lift.width_pos k.large
  have u := k.geom.thin.trans k.geom.unit
  have r := h.error.slope x
  rw [peak_eq k.large] at r
  rw [h.first,show ∀ a b c : ℝ, a+b+c-a=b+c by intros; ring]
  apply (abs_add_le ..).trans
  have d := pow_le_pow_of_le_one v.le u (by decide : 2≤4)
  linarith only [r,d,(k.geom.lift_bounds k.profile.lift x).1,
    le_mul_of_one_le_left (sq_nonneg (Lift.width N)) k.one]

theorem slope_error (x : ℝ) :
    |deriv f x - δ^12*carrier F x*deriv initialShape (N*x)| ≤ 7*C*Lift.width N^2 := by
  have k := h.limits
  have j := k.geom
  have v := Lift.width_pos k.large
  have u := j.thin.trans j.unit
  have c := k.pos
  have i : 3*C/N≤3*C*Lift.width N^2 := by
    have p := j.room.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one v.le u (by decide : 2≤5)) k.large.le)
    rw [div_le_iff₀ k.large]
    linear_combination 3*C*p
  have y := (k.profile.slope_error k.large k.gain k.unit x).trans i
  apply (abs_sub_le _ (deriv (packet F N (δ^12)) x) _).trans
  linarith only [h.slow_slope x,y]

end Outline

end

/-! ## Using the support gap to restore the sine factors -/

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
namespace Budget
variable (h : Budget F C N δ T)
include h

theorem packet_slope (q : ℝ) : |deriv (packet F N (δ^12)) q| ≤ |sin q|/2 := by
  by_cases a : angle q∈F.A.K
  · have u := h.small
    have r : 2*δ < |sin q| := lt_of_not_ge fun i => h.quiet i a
    have b := h.profile.slope h.geom.pos h.gain h.unit (by positivity) h.frequency q
    have c := h.pos
    have s : δ^12≤δ^2 := h.geom.power (by decide)
    linarith only [b,r,mul_le_mul_of_nonneg_left s c.le,
      mul_le_mul_of_nonneg_right h.cost u.le,u]
  rw [(constant_derivatives (packet_away a N (δ^12))).1,abs_zero]
  positivity

theorem packet_bend (q : ℝ) :
    |deriv (deriv (packet F N (δ^12))) q| ≤ 6*C^3*δ^12*N*|sin q|^2 := by
  have p := h.large
  have s := h.small
  have c := h.pos
  by_cases a : angle q∈F.A.K
  · apply (h.profile.second h.geom.one h.gain h.unit (by positivity) h.frequency q).trans
    linear_combination 6*C^2*N*δ^12 * h.profile.support _ a
  rw [(constant_derivatives (packet_away a N (δ^12))).2,abs_zero]
  positivity

theorem room (s : Lift.width N≤|sin q|) : 1≤δ^12*N*|sin q|^2 := by
  have k := h.geom
  have p := h.large
  have r := Lift.width_pos p
  have d : Lift.width N^3≤δ^12 :=
    (pow_le_of_le_one r.le (k.thin.trans k.unit) (by decide : 3≠0)).trans
      (k.width.trans (k.power (by decide)))
  calc
    1 ≤ N*Lift.width N^5 := k.room
    _ = Lift.width N^3*N*Lift.width N^2 := by ring
    _ ≤ _ := by gcongr

end Budget

end

/-! ## Both radial integral estimates on the actual initial curve -/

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
namespace Outline
variable (h : Outline γ F C N δ T z f g)
include h

theorem slope (s : Lift.width N≤|sin q|) : |deriv f q| ≤ |sin q| := by
  have k := h.limits
  have r := Lift.width_pos k.large
  have c := k.pos
  have j : C*Lift.width N≤C*δ := mul_le_mul_of_nonneg_left k.geom.thin c.le
  have v : 4*C*Lift.width N^2≤Lift.width N/2 := by
    linarith only [mul_le_mul_of_nonneg_right k.cost r.le,
      mul_le_mul_of_nonneg_right j r.le,r]
  linarith only [s,k.packet_slope q,(abs_sub_abs_le_abs_sub _ _).trans
    ((h.slow_slope q).trans v)]

theorem bend (s : Lift.width N≤|sin q|) :
    1+|iteratedDeriv 2 f q| ≤ 20*C^3*δ^12*N*|sin q|^2 := by
  have k := h.limits
  have c := k.pos
  have u := (le_self_pow₀ k.one (by decide : 3≠0)).trans
    (le_mul_of_one_le_right (by positivity : 0≤C^3) (k.room s))
  rw [h.second]
  have p := abs_add_le (deriv (deriv (packet F N (δ^12))) q) (deriv (deriv (Lift.initial N)) q)
  linarith only [u,k.one,k.packet_bend q,(k.geom.lift_bounds k.profile.lift q).2,
    h.error.second q,p,abs_add_le (deriv (deriv (packet F N (δ^12))) q+
      deriv (deriv (Lift.initial N)) q) (iteratedDeriv 2 g q)]

theorem middle (s : Lift.width N≤|sin q|) : Middle γ N δ q := by
  have c := h.limits.pos
  exact h.height.middle (h.slope s) (by positivity : 0≤20*C^3*δ^12) (h.bend s)
    h.limits.curvature

theorem bounds : Bounds γ N δ (Parameters.peak N) := by
  refine ⟨h.height.toShape,peak_pos h.limits.large,h.limits.geom.tiny,fun q => ?_⟩
  exact (le_total (Lift.width N) |sin q|).imp h.middle h.cap

theorem weighted (k : p.im≤0) :
    localBending γ (δ^4) p≤δ^18 ∧ δ^5*localLength γ (δ^4) p≤1 :=
  ⟨h.bounds.energy k,h.bounds.length k⟩

end Outline

end

/-! ## Comparing the unit tangent without dividing by a sine at a turn -/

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
namespace Outline
variable (h : Outline γ F C N δ T z f g)
include h

theorem tangent (v x : ℝ) :
    (Flow.tangent γ x).im - v*(Flow.tangent γ x).re =
      (deriv f x + v*sin x) / width (deriv f x) (sin x) := by
  have j := h.height
  simp only [Flow.tangent,Flow.arcDerivative,Complex.smul_im,Complex.smul_re,
    smul_eq_mul,j.dx,j.dy,j.speed_eq]
  have k := j.width_ne x
  have p := j.pos
  field_simp
  ring

theorem local_estimate {V : ℝ → ℝ → ℝ}
    (u : |N*f x - V 0 (N*cos x)| ≤ δ^41/2)
    (v : |deriv f x + spatial V 1 0 (N*cos x)*sin x| ≤ δ^41/2*|sin x|) :
    localError γ V x≤δ^82 := by
  have k := h.height
  have p := h.limits.small
  have r : |(Flow.tangent γ x).im - spatial V 1 0 (N*cos x)*(Flow.tangent γ x).re| ≤
      δ^41/2 := by
    rw [h.tangent,abs_div,abs_of_pos (k.width_ne x),div_le_iff₀ (k.width_ne x)]
    exact v.trans (mul_le_mul_of_nonneg_left (abs_le_width ..) (by positivity))
  rw [localError,k.real,k.imag]
  have a := pow_le_pow_left₀ (abs_nonneg _) u 2
  have b := pow_le_pow_left₀ (abs_nonneg _) r 2
  rw [sq_abs] at a b
  linarith only [a,b,pow_nonneg p.le 82]

end Outline

end

/-! ## A single frozen solution for a horizontal interval -/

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
variable {V : ℝ → ℝ → ℝ}

/-- We only compare on the part of the curve outside the two high tips. -/
def Fits (f : ℝ → ℝ) (N δ : ℝ) (V : ℝ → ℝ → ℝ) (x : ℝ) :=
  |N*f x - V 0 (N*cos x)| ≤ δ^41/2 ∧
    |deriv f x + spatial V 1 0 (N*cos x)*sin x| ≤ δ^41/2*|sin x|

def Nearby (N δ x y : ℝ) := δ^4*N*|cos x-cos y| ≤ 4

def Models (f : ℝ → ℝ) (N δ T : ℝ) :=
  ∀ y ∈ Icc 0 π, Lift.width N≤sin y →
    ∃ V, Trial V ∧ Shallow V (δ^3) ∧ (∀ a, δ^37<V T a) ∧
      ∀ x, Lift.width N≤|sin x| → Nearby N δ x y → Fits f N δ V x

theorem upper_angle (q : ℝ) : ∃ y ∈ Icc 0 π, cos y=cos q ∧ sin y=|sin q| := by
  refine ⟨arccos (cos q),⟨arccos_nonneg _,arccos_le_pi _⟩,
    cos_arccos (neg_one_le_cos _) (cos_le_one _),?_⟩
  rw [sin_arccos,←sin_sq,sqrt_sq_eq_abs]

namespace Outline
variable (h : Outline γ F C N δ T z f g)
include h

theorem nearby (r : δ^4*‖γ q-p‖≤2) (u : δ^4*‖γ x-p‖≤2)
    (w : cos y=cos q) : Nearby N δ x y := by
  have t : |(γ x-p).re-(γ q-p).re|≤‖γ x-p‖+‖γ q-p‖ :=
    (abs_sub ..).trans (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _))
  rw [Complex.sub_re,Complex.sub_re,h.height.real,h.height.real,sub_sub_sub_cancel_right,
    ←mul_sub,abs_mul,abs_of_pos h.limits.large] at t
  rw [Nearby,w]
  linarith only [r,u,mul_le_mul_of_nonneg_left t (by positivity : 0≤δ^4)]

theorem ready (a : Models f N δ T) : Ready γ T δ := by
  apply h.bounds.ready h.limits.geom.duration h.limits.geom.time
  rintro p k ⟨q,r⟩
  obtain ⟨y,i,w,b⟩ := upper_angle q
  obtain ⟨V,d,j,u,l⟩ := a y i ((h.outside k r).le.trans_eq b.symm)
  refine ⟨V,d,j,u _,fun x z => ?_⟩
  obtain ⟨m,n⟩ := l x (h.outside k z).le (h.nearby r z w)
  exact h.local_estimate m n

end Outline

end

end WeightedOval

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WeightedOval.outline
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.raised
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.cap
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.outside
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.first
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.second
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.slope_error
#print axioms MigrationGeometry.Carrier.WeightedOval.Budget.packet_slope
#print axioms MigrationGeometry.Carrier.WeightedOval.Budget.packet_bend
#print axioms MigrationGeometry.Carrier.WeightedOval.Budget.room
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.slope
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.bend
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.bounds
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.weighted
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.tangent
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.local_estimate
#print axioms MigrationGeometry.Carrier.WeightedOval.upper_angle
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.nearby
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.ready
