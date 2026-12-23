import Migration.Carrier.TimeSynthesis.ShiftKernelDecay
import Migration.Carrier.MovingDensity.LowSymbolBounds

/-! # The two genuine periodic resolvents along the geometric thickness curve -/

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
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open MovingDensity
variable {x y D K : ℝ} {w : ℂ} {P : Split}

def family (f : ℝ → ℂ) (y : ℝ) := f (exp y)

def localize (f : ℝ → ℂ) (d : ℝ) (t : ℝ) := f (d*exp t)

def Admits (N A B : ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ d ∈ Icc (lower N) (upper N), Control (localize f d) A B

theorem log_window (p : 0<N) (q : x ∈ Icc (log (lower N)) (log (upper N))) :
    exp x ∈ Icc (lower N) (upper N) := by
  have a : 0<lower N := rpow_pos_of_pos p _
  have b : 0<upper N := rpow_pos_of_pos p _
  exact ⟨(log_le_iff_le_exp a).mp q.1,(le_log_iff_exp_le b).mp q.2⟩

theorem increment (f : ℝ → ℂ) (x : ℝ) :
    (fun t => family f (t+x)) = localize f (exp x) := by
  funext t
  rw [family,add_comm,exp_add,localize]

theorem major_order (a : 0≤A) (b : 1≤B) (k : j≤J) : major A B j ≤ major A B J :=
  mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le k))
    (pow_le_pow_right₀ b k) (by have := zero_le_one.trans b; positivity)
    (Nat.cast_nonneg _)) a

theorem Admits.band (h : Admits N A B f) (p : 1≤N) (u : 1≤B) (J : ℕ) :
    OnBand (log (lower N)) (log (upper N)) J (major A B J) (family f) := by
  have n := zero_lt_one.trans_le p
  have e : lower N ∈ Icc (lower N) (upper N) :=
    ⟨le_rfl,rpow_le_rpow_of_exponent_le p (by norm_num : -(101/100:ℝ)≤ -(77/100:ℝ))⟩
  refine ⟨major_nonneg (h _ e).pos (zero_le_one.trans u) _,fun x i => ?_,fun j k x i => ?_⟩
  · have b := (h _ (log_window n i)).smooth
    have q : ContDiffAt ℝ ∞ (localize f (exp x)) (x-x) := by simpa using b
    have r := q.comp (f:=fun t => t-x) x (contDiffAt_id.sub contDiffAt_const)
    rw [←increment] at r
    simpa only [Function.comp_def,sub_add_cancel] using r
  · have q := h _ (log_window n i)
    have r := q.bound j
    simp only [←increment,iteratedDeriv_comp_add_const,zero_add] at r
    exact r.trans (major_order q.pos u k)

theorem Admits.decay (h : Admits N A S f) (p : 1≤N) (u : 1≤S)
    (r : 1≤J) (v : Parameters.Control J N B c d l) :
    Decay J (major A S J*(1+2*distance J c B N)) (rate J (cap J c)*speed N)
      (tailSpectrum (logOf d) (log l) (family f)) :=
  actual_decay p r v (h.band p u J)

end

/-! ## Uniform costs and exact kernels on the full interval of thicknesses -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open MovingDensity
variable {x y D K : ℝ} {w : ℂ} {P : Split}
variable {m : ℝ}

def shifts (d : ℝ → ℝ) (l : ℝ) (f : ℝ → ℂ) :=
  transform (fun t => f (d t)-f l)

structure Kernel (J : ℕ) (A B S : ℝ) (d : ℝ → ℝ) (l : ℝ) (f : ℝ → ℂ) : Prop where
  tail : ‖f l‖ ≤ A
  decay : Decay J B S (shifts d l f)
  exact_at : ∀ t, f l + TimeFourier.inverse (shifts d l f) t = f (d t)

theorem log_range (v : Parameters.Control J N B c d l) (p : 0<N) :
    l ∈ Icc (lower N) (upper N) ∧ 0<l ∧ ∀ t, 0<d t := by
  have n : 0<lower N := rpow_pos_of_pos p _
  have a : l ∈ Icc (lower N) (upper N) :=
    isClosed_Icc.mem_of_tendsto v.ends.2 (Eventually.of_forall v.range)
  exact ⟨a,n.trans_le a.1,fun t => n.trans_le (v.range t).1⟩

theorem Admits.kernel (h : Admits N A S f) (p : 1≤N) (u : 1≤S)
    (r : 2≤J) (v : Parameters.Control J N B c d l) :
    Kernel J A (major A S J*(1+2*distance J c B N)) (rate J (cap J c)*speed N) d l f := by
  obtain ⟨q,e,w⟩ := log_range v (zero_lt_one.trans_le p)
  have y : remainder (logOf d) (log l) (family f) = fun t => f (d t)-f l := by
    funext t
    rw [remainder,family,family,logOf,exp_log (w t),exp_log e]
  have k : 1≤J := by omega
  refine ⟨?_,?_,fun t => ?_⟩
  · simpa [major,localize] using (h l q).bound 0
  · have i := h.decay p u k v
    rw [tailSpectrum,y] at i
    exact i
  · have i := (actual_run p k v).reconstruct (h.band p u J) r
      (one_le_rpow p (by norm_num : (0:ℝ)≤47/100)) t
    rw [tailSpectrum,y,family,family,logOf,exp_log (w t),exp_log e] at i
    exact i

def ceiling (N : ℝ) := MovingDensity.loss (lower N)
def budget (N : ℝ) := inverseRate (lower N)+18

structure Thin (N : ℝ) (w : ℂ) : Prop where
  one : 1≤N
  small : upper N≤1/200000000
  line : w.re=1/2

namespace Thin
variable (h : Thin N w)
include h

theorem params (r : x∈Icc (lower N) (upper N)) : Params x w :=
  ⟨(rpow_pos_of_pos (zero_lt_one.trans_le h.one) _).trans_le r.1,r.2.trans h.small,h.line⟩

theorem bottom : Params (lower N) w :=
  h.params ⟨le_rfl,rpow_le_rpow_of_exponent_le h.one (by norm_num :
    -(101/100:ℝ)≤ -(77/100:ℝ))⟩

theorem ceilings : 1≤ceiling N ∧ 1≤budget N := by
  have t := h.bottom.loss_ge
  exact ⟨t,by unfold budget inverseRate; linarith⟩

theorem loss_le (r : x∈Icc (lower N) (upper N)) :
    MovingDensity.loss x ≤ ceiling N := by
  unfold ceiling MovingDensity.loss
  have y := h.bottom.pos
  have z := (h.params r).pos
  have l : 0<Density.Phase.heightC := by linarith [Density.Phase.height_large]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (log_le_log (by positivity)
    (div_le_div_of_nonneg_left (by norm_num) y r.1)) _) (by positivity)

theorem budget_le (r : x∈Icc (lower N) (upper N)) : inverseRate x+18 ≤ budget N := by
  unfold budget inverseRate
  have z := h.loss_le r
  unfold ceiling at z
  linarith

theorem ceiling_log :
    ceiling N ≤ (213820*Density.Phase.heightC)*(3+101/100)*Correction.loss 1 N := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (cost_power (by norm_num : (0:ℝ)<101/100) h.one)
    (by have := Density.Phase.height_large; positivity)

end Thin

end

/-! ## Genuine kernels for every normalized output of both the full and reduced inverses -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open MovingDensity
variable {x y D K : ℝ} {w : ℂ} {P : Split}
variable {m : ℝ}

inductive Field where
  | height | slope | second | density | current | turn | quotient
  deriving DecidableEq, Fintype

def observe (m x d : ℝ) (s : State) : Field → ℂ
  | .height => m*s.val .y x
  | .slope => s.val .z x
  | .second => (R d x:ℂ)*(↑(W d m .J x):ℂ)⁻¹*s.val .zq x
  | .density => (R d x:ℂ)*s.val .b x
  | .current => (↑(W d m .J x):ℂ)⁻¹*s.val .current x
  | .turn => (↑(1/m+d):ℂ)*s.val .b 0
  | .quotient => (R d x:ℂ)*(R d x:ℂ)*(↑(W d m .J x):ℂ)⁻¹*s.val .r x

theorem ray_weight (d m x t : ℝ) : (↑(W (d*exp t) m .J x):ℂ) = rayJ d m x t := by
  rw [rayJ_eq]
  simp only [W,R,rayR,MovingDensity.factor]
  push_cast
  ring

theorem field_control (s : ℝ → State)
    (a : Normalized D m (fun t => s (D*exp t)) A S) (x : ℝ) (i : Field) :
    Control (localize (fun d => observe m x d (s d) i) D) A S := by
  unfold localize
  cases i
  · exact a.height x
  · exact a.slope x
  · simp only [observe,ray_weight]
    exact a.second x
  · exact a.density x
  · simp only [observe,ray_weight]
    exact a.current x
  · exact a.turn
  · simp only [observe,ray_weight]
    exact a.quotient x

def all (P : Split) (w : ℂ) (d : ℝ) : State :=
  MovingDensity.inverse d w (P.load d)

def reduced (P : Split) (w : ℂ) (d : ℝ) : State :=
  MovingDensity.inverse d w P.low

theorem fields (t : Thin N w) (p : P.Five m K) (v : 0<m) (q : m^2=1+|w.im|)
    (x : ℝ) (i : Field) :
    Admits N (ceiling N*K) (budget N) (fun d => observe m x d (all P w d) i) ∧
    Admits N (ceiling N*K) (budget N) (fun d => observe m x d (reduced P w d) i) := by
  constructor
  · intro d r
    exact (field_control (all P w) (p.normalized (t.params r) v q) x i).mono
      (mul_le_mul_of_nonneg_right (t.loss_le r) p.pos) (t.budget_le r)
  · intro d r
    have a := t.params r
    exact (field_control (reduced P w) ((p.low_symbol a v q).normalized a.pos v) x i).mono
      (mul_le_mul_of_nonneg_right (t.loss_le r) p.pos) (t.budget_le r)

def kernelCost (J : ℕ) (N B : ℝ) (c : ℕ → ℝ) (A : ℝ) :=
  major A (budget N) J * (1+2*distance J c B N)

theorem both_kernels (t : Thin N w) (p : P.Five m K) (v : 0<m) (q : m^2=1+|w.im|)
    (r : 2≤J) (h : Parameters.Control J N B c d l) (x : ℝ) (i : Field) :
    let W := Kernel J (ceiling N*K) (kernelCost J N B c (ceiling N*K))
        (rate J (cap J c)*speed N) d l
    W (fun u => observe m x u (all P w u) i) ∧
    W (fun u => observe m x u (reduced P w u) i) := by
  obtain ⟨a,b⟩ := fields t p v q x i
  exact ⟨a.kernel t.one t.ceilings.2 r h,b.kernel t.one t.ceilings.2 r h⟩

end

end TimeSynthesis

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeSynthesis.Admits.band
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Admits.decay
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Admits.kernel
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Thin.ceiling_log
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Thin.budget_le
#print axioms MigrationGeometry.Carrier.TimeSynthesis.fields
#print axioms MigrationGeometry.Carrier.TimeSynthesis.both_kernels
