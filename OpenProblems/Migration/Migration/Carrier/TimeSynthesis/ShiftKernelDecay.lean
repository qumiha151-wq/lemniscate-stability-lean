import Migration.Carrier.TimeSynthesis.CompositionBounds
import Migration.Carrier.TimeAlgebra.WeightedSlopeSquare

/-! # The two simultaneous frequency-shift bounds and the common constant at infinity -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TimeSynthesis

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H R S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}

theorem transform_deriv (i : Integrable f) (s : Differentiable ℝ f)
    (p : Integrable (deriv f)) (ξ : ℝ) :
    transform (deriv f) ξ = (ξ:ℂ)*Complex.I*transform f ξ := by
  rw [transform,Real.fourier_deriv i s p,transform]
  simp only [smul_eq_mul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have h : (π:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem transform_jet (s : ContDiff ℝ J f)
    (p : ∀ j≤J, Integrable (iteratedDeriv j f)) (r : k≤J) (ξ : ℝ) :
    transform (iteratedDeriv k f) ξ = ((ξ:ℂ)*Complex.I)^k * transform f ξ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : k<J := r
    have b := p (k+1) r
    rw [iteratedDeriv_succ] at b ⊢
    rw [transform_deriv (p k h.le) (s.differentiable_iteratedDeriv k
      (by exact_mod_cast h)) b,ih h.le,pow_succ']
    ring

theorem moment (s : ContDiff ℝ J f)
    (p : ∀ j≤J, Integrable (iteratedDeriv j f)) (r : k≤J) (ξ : ℝ) :
    |ξ| ^ k * ‖transform f ξ‖ ≤ ∫ t, ‖iteratedDeriv k f t‖ := by
  have e := norm_transform (iteratedDeriv k f) ξ
  rwa [transform_jet s p r,norm_mul,norm_pow,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs] at e

def tailSpectrum (g : ℝ → ℝ) (l : ℝ) (f : ℝ → ℂ) := transform (remainder g l f)

structure Decay (J : ℕ) (B S : ℝ) (U : ℝ → ℂ) : Prop where
  pos : 0≤B
  speed : 1≤S
  cont : Continuous U
  first : ∀ ξ, (1+|ξ|)*‖U ξ‖≤B
  fast : ∀ j≤J, ∀ ξ, |ξ| ^ j * ‖U ξ‖ ≤ B*S^j

namespace Run

variable (u : Run a b l J C S V g) (h : OnBand a b J H f)
include u h

theorem jets (r : 1≤J) (j : ℕ) (e : j≤J) : Integrable (iteratedDeriv j (remainder g l f)) := by
  by_cases t : j=0
  · rw [t,iteratedDeriv_zero]
    exact (u.rem_bound h r).1
  exact (u.rem_jet h (Nat.pos_of_ne_zero t) e).int

theorem spectral (r : 1≤J) (s : 1≤S) :
    Decay J (H*(1+2*V)) (rate J C*S) (tailSpectrum g l f) := by
  have y : 0≤V := (integral_nonneg (fun t => abs_nonneg _)).trans u.distBound
  have w := h.pos
  have v := mul_nonneg w y
  have t := u.rem_smooth h
  have i := u.jets h r
  have d := u.rem_bound h r
  refine ⟨by positivity,one_le_mul_of_one_le_of_one_le (rate_one u.one _) s,
    transform_continuous d.1,fun ξ => ?_,fun j e ξ => ?_⟩
  · have m := moment t i r ξ
    rw [iteratedDeriv_one,pow_one] at m
    unfold tailSpectrum
    linarith [(norm_transform _ ξ).trans d.2,m.trans (u.rem_variation h r)]
  · cases j with
    | zero =>
      rw [pow_zero,pow_zero,one_mul,mul_one]
      exact (norm_transform _ ξ).trans (d.2.trans (by linarith))
    | succ j =>
      apply (moment t i e ξ).trans
      apply (u.rem_jet h (Nat.succ_pos _) e).mass.trans
      exact mul_le_mul_of_nonneg_right (by linarith)
        (pow_nonneg (mul_nonneg (zero_le_one.trans (rate_one u.one _)) u.speed) _)

end Run

end

/-! ## The heat-generated thickness has speed N to the 47/100 and logarithmic variation -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H R S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}

def lower (N : ℝ) := N^(-(101/100:ℝ))
def upper (N : ℝ) := N^(-(77/100:ℝ))
def speed (N : ℝ) := N^(47/100:ℝ)
def cap (J : ℕ) (c : ℕ → ℝ) := 1+∑ i ∈ range J, |c i|
def distance (J : ℕ) (c : ℕ → ℝ) (B N : ℝ) := B+cap J c*log N

theorem cap_one (J : ℕ) (c : ℕ → ℝ) : 1≤cap J c :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

theorem cap_ge (e : i+1≤J) : c i ≤ cap J c := by
  have w : i∈range J := mem_range.mpr e
  exact (le_abs_self _).trans ((single_le_sum (f:=fun k => |c k|)
    (fun k _ => abs_nonneg _) w).trans (le_add_of_nonneg_left zero_le_one))

theorem actual_run (p : 1≤N) (r : 1≤J) (h : Parameters.Control J N B c d l) :
    Run (log (lower N)) (log (upper N)) (log l) J (cap J c) (speed N) (distance J c B N)
      (logOf d) := by
  have n := zero_lt_one.trans_le p
  have m := log_nonneg p
  have a : 0<lower N := rpow_pos_of_pos n _
  have y : 0≤B := (integral_nonneg fun _ => abs_nonneg _).trans h.distance
  have b := zero_le_one.trans (cap_one J c)
  have w (x : ℝ) (v : x∈Icc (lower N) (upper N)) :
      log x ∈ Icc (log (lower N)) (log (upper N)) :=
    ⟨log_le_log a v.1,log_le_log (a.trans_le v.1) v.2⟩
  have q (i : ℕ) (s : i+1≤J) :
      c i*N^((47/100:ℝ)*↑(i+1:ℕ))≤cap J c*speed N^(i+1) := by
    rw [speed,rpow_mul_natCast n.le]
    exact mul_le_mul_of_nonneg_right (cap_ge s) (by positivity)
  refine ⟨⟨cap_one _ _,(rpow_pos_of_pos n _).le,
    h.smooth.log (fun t => (a.trans_le (h.range t).1).ne'),?_,?_,?_⟩,
    fun t => w _ (h.range t),w _ (isClosed_Icc.mem_of_tendsto h.ends.2
      (Eventually.of_forall h.range)),h.integrable,h.distance.trans
        (le_add_of_nonneg_right (mul_nonneg b m)),?_⟩
  · exact fun i s t => ((h.derivatives i s).2.2.2.1 t).trans (q i s)
  · exact fun i s => (h.derivatives i s).2.2.1
  · exact fun i s => (h.derivatives i s).2.2.2.2.1.trans (q i s)
  · rw [←iteratedDeriv_one]
    exact ((h.derivatives 0 r).2.2.2.2.2 rfl).trans
      ((mul_le_mul_of_nonneg_right (cap_ge r) m).trans (le_add_of_nonneg_left y))

theorem actual_decay (p : 1≤N) (r : 1≤J) (h : Parameters.Control J N B c d l)
    (v : OnBand (log (lower N)) (log (upper N)) J H f) :
    Decay J (H*(1+2*distance J c B N)) (rate J (cap J c)*speed N)
      (tailSpectrum (logOf d) (log l) f) :=
  (actual_run p r h).spectral v r (one_le_rpow p (by norm_num : (0:ℝ)≤47/100))

end

/-! ## The minimum of two Fourier bounds and exact reconstruction with the constant restored -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H R S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}

namespace Decay
variable (h : Decay J B S U)
include h

theorem zeroth (ξ : ℝ) : ‖U ξ‖≤B := by simpa using h.fast 0 (Nat.zero_le _) ξ

theorem moment_bound (j : ℕ) (e : j≤J) (ξ : ℝ) :
    (1+|ξ|)^j * ‖U ξ‖ ≤ B*(2*S)^j := by
  have p := h.pos
  have s := h.speed
  rw [add_comm,add_pow,Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ range (j+1), (j.choose i:ℝ)*(B*S^j) := by
      refine sum_le_sum fun i hi => ?_
      have r : i≤j := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [one_pow,mul_one,mul_comm _ (j.choose i:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left ((h.fast i (r.trans e) ξ).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s r) p)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [←sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
      ring

theorem estimate (j : ℕ) (e : j≤J) (ξ : ℝ) :
    ‖U ξ‖ ≤ B*min (1/(1+|ξ|)) ((2*S)^j/(1+|ξ|)^j) := by
  rw [mul_min_of_nonneg _ _ h.pos]
  refine le_min ?_ ?_
  · rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
    exact h.first ξ
  · rw [←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
    exact h.moment_bound j e ξ

theorem integrable (r : 2≤J) : Integrable U := by
  apply ((envelope_integrable (le_refl (2:ℝ)) (le_refl 1)).const_mul
    (B*(2*S)^2)).mono' h.cont.aestronglyMeasurable
  refine Eventually.of_forall fun ξ => ?_
  rw [envelope,pow_one,←mul_div_assoc,mul_one,
    le_div_iff₀ (by have := scale_pos 2 ξ; positivity),mul_comm]
  apply le_trans _ (h.moment_bound 2 r ξ)
  exact mul_le_mul_of_nonneg_right (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by unfold scale; linarith [abs_nonneg ξ]) (by positivity))
    (norm_nonneg _)

end Decay

theorem Run.reconstruct (u : Run a b l J C S V g) (h : OnBand a b J H f)
    (r : 2≤J) (v : 1≤S) (t : ℝ) :
    f l + inverse (tailSpectrum g l f) t = f (g t) := by
  have e : 1≤J := by omega
  rw [tailSpectrum,inverse_transform (u.rem_bound h e).1
    ((u.spectral h e v).integrable r) (u.rem_smooth h).continuous,remainder]
  abel

end

end TimeSynthesis

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeSynthesis.transform_jet
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Run.spectral
#print axioms MigrationGeometry.Carrier.TimeSynthesis.actual_run
#print axioms MigrationGeometry.Carrier.TimeSynthesis.actual_decay
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Decay.estimate
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Decay.integrable
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Run.reconstruct
