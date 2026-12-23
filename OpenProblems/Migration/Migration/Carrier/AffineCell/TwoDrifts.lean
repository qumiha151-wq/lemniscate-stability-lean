import Migration.Carrier.AffineCell.TimeContinuousLabels
import Migration.Carrier.AffineCell.SubcriticalLaunch

/-! # The two tangential compensations at release -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace AffineCell

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r t P D a x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

variable {A : Slice} {γ : ℝ → ℂ}
open Modulation


open ArcGauge NormalFlow
variable {b : ℝ} {q w p : ℝ → ℝ → ℝ} {i : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → ℝ → F}

theorem orders_of_rows (h : ∀ a b, Rows a b 0 W) (j : ℕ) : SpaceOrder j W := by
  have c : Continuous (Function.uncurry W) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have k := (h (z.1-1) (z.1+1)).joint (t:=z.1) ⟨sub_one_lt _,lt_add_one _⟩ z.2
    exact k.continuousAt.comp (f:=fun x : ℝ × ℝ => (x.2,x.1))
      (continuousAt_snd.prodMk continuousAt_fst)
  induction j generalizing W with
  | zero => exact zero_order c
  | succ j ih =>
    have k (t x : ℝ) : HasDerivAt (W t) (deriv (W t) x) x :=
      (h (t-1) (t+1)).layer.next 0 (x,t) ⟨mem_univ _,sub_one_lt _,lt_add_one _⟩
    have v (a b) := (h a b).partial
    apply higher_order c k (ih v ?_)
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have s := (v (z.1-1) (z.1+1)).joint (t:=z.1) ⟨sub_one_lt _,lt_add_one _⟩ z.2
    exact s.continuousAt.comp (f:=fun x : ℝ × ℝ => (x.2,x.1))
      (continuousAt_snd.prodMk continuousAt_fst)

theorem stress_cycle (p : Function.Periodic f period) (s : ContDiff ℝ ∞ f) :
    Function.Periodic (integralStress f) period := by
  let g := AngleRecovery.stress f
  let u := AngleRecovery.average g
  have c : Continuous g := continuous_stress (s.of_le (by decide))
  have v : Continuous (fun x => g x - u) := c.sub continuous_const
  have y : Function.Periodic (fun x => g x - u) period := by
    intro x
    simp only [g,AngleRecovery.stress,periodic_jet p 1 x,periodic_jet p 2 x]
  have e : (∫ x in (0:ℝ)..period, g x - u) = 0 := by
    rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    unfold u AngleRecovery.average
    rw [mul_div_cancel₀ _ PhysicalModes.period_pos.ne',sub_self]
  intro x
  change (∫ y in (0:ℝ)..x+period, g y - u) = ∫ y in (0:ℝ)..x, g y - u
  rw [← intervalIntegral.integral_add_adjacent_intervals (v.intervalIntegrable 0 x)
    (v.intervalIntegrable x (x+period)),y.intervalIntegral_add_eq _ 0,zero_add,e,add_zero]

namespace Run
variable (B : Run P)

def advect (t x : ℝ) := -(B.speed t ^ 4)⁻¹ * tangentRate (B.angle t) x

theorem advect_of_rows (u : Rows a b j B.angle) (w : Rows a b j (fun t _ => B.speed t)) :
    Rows a b j B.advect :=
  (row_neg ((w.pow 4).inv (fun t _ _ => pow_ne_zero 4 (B.pos t).ne'))).mul (row_tangent u)

theorem advect_rows (b : ℝ) (j : ℕ) : Rows 0 b j B.advect :=
  B.advect_of_rows (B.jet_rows b j).1 (B.jet_rows b j).2

theorem drift : Drift B.advect := by
  constructor
  · exact orders_of_rows (W:=B.advect) (fun _ _ => B.advect_of_rows
      (start_rows (fun _ _ _ _ => B.angle_slab ..)) (row_const_time B.speed_cont))
  intro t x
  have p := B.cycle t
  change B.advect t (x+period) = _
  simp only [advect,tangentRate,stress_cycle p (B.regular _) x,
    periodic_jet p 1 x,periodic_jet p 2 x]

end Run

end

/-! ## Spatial jets of a smooth incoming motion up to its final time -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r t P D a x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

variable {A : Slice} {γ : ℝ → ℂ}
open Modulation


open ArcGauge NormalFlow
variable {b : ℝ} {q w p : ℝ → ℝ → ℝ} {i : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → ℝ → F}

/-- A smooth incoming solution with arbitrary tangential speed. -/
structure Past (P : ℝ) (Z : ℝ → ℝ → ℂ) : Prop where
  smooth : ∀ t ≤ 0, ∀ x, ContDiffAt ℝ ∞ (Function.uncurry Z) (t,x)
  regular : ∀ t ≤ 0, ∀ x, deriv (Z t) x ≠ 0
  shift : ∀ t ≤ 0, ∀ x, Z t (x+2*π) = Z t x + (P:ℂ)
  normal : ∀ t ≤ 0, ∀ x, normalDefect Z t x = 0

theorem past_cut {B : Departure.Branch} {d : ℝ} (k : B.Matches d) :
    Past step (B.trajectory (B.cut d)) :=
  ⟨fun _ i => branch_smooth B (by rw [abs_of_pos k.1]; exact k.2.1) i,
    fun t i => (k.2.2.2.2.1 t i).regular,fun t i => (k.2.2.2.2.1 t i).shift,
    fun t i => (k.2.2.2.2.1 t i).equation⟩

def timeVector (W : ℝ → ℝ → E) (t x : ℝ) := deriv (fun s => W s x) t

theorem partial_space (d : ContDiffAt ℝ ∞ (Function.uncurry W) (t,x)) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun t => deriv (W t))) (t,x) := by
  have l : ContDiffAt ℝ ∞ (Function.uncurry (fun z : ℝ × ℝ => W z.1)) ((t,x),x) :=
    d.comp ((t,x),x) (f:=fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.2))
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact (l.fderiv (m:=∞) (n:=∞) (g:=Prod.snd) contDiffAt_snd
    (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))

theorem partial_time (d : ContDiffAt ℝ ∞ (Function.uncurry W) (t,x)) :
    ContDiffAt ℝ ∞ (Function.uncurry (timeVector W)) (t,x) := by
  have l : ContDiffAt ℝ ∞ (Function.uncurry (fun z : ℝ × ℝ => fun y => W y z.2)) ((t,x),t) :=
    d.comp ((t,x),t) (f:=fun z : (ℝ × ℝ) × ℝ => (z.2,z.1.2))
      (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))
  exact (l.fderiv (m:=∞) (n:=∞) (g:=Prod.fst) contDiffAt_fst
    (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))

theorem space_pull (k : Continuous f)
    (e : ∀ t x, ContDiffAt ℝ ∞ (Function.uncurry W) (f t,x)) (j : ℕ) :
    SpaceOrder j (fun t => W (f t)) := by
  induction j generalizing W with
  | zero =>
    refine zero_order (continuous_iff_continuousAt.mpr fun z => ?_)
    exact (e z.1 z.2).continuousAt.comp (f:=fun x : ℝ × ℝ => (f x.1,x.2))
      ((k.comp continuous_fst).continuousAt.prodMk continuousAt_snd)
  | succ j ih =>
    have v : Continuous (Function.uncurry (fun t => W (f t))) := (ih e).cont
    refine higher_order v ?_ (ih (W:=fun s => deriv (W s))
      (fun t x => partial_space (e t x)))
    intro t x
    exact (((e t x).comp x (f:=fun y => (f t,y))
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt

def holdLeft (Z : ℝ → ℝ → E) (t : ℝ) := Z (min t 0)

theorem freeze (e : ∀ t ≤ 0, ∀ x, ContDiffAt ℝ ∞ (Function.uncurry W) (t,x)) (j : ℕ) :
    SpaceOrder j (holdLeft W) :=
  space_pull (continuous_id.min continuous_const) (fun t x => e _ (min_le_right t 0) x) j

end

/-! ## Compensating the incoming tangential velocity through the endpoint -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r t P D a x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

variable {A : Slice} {γ : ℝ → ℂ}
open Modulation


open ArcGauge NormalFlow
variable {b : ℝ} {q w p : ℝ → ℝ → ℝ} {i : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → ℝ → F}

def compensation (Z : ℝ → ℝ → ℂ) (t x : ℝ) :=
  -inner ℝ (Flow.tangent (Z t) x) (timeVector Z t x) / Flow.speed (Z t) x

theorem velocity_at (d : ContDiffAt ℝ ∞ (Function.uncurry W) (t,x)) :
    HasDerivAt (fun s => W s x) (timeVector W t x) t :=
  ((d.comp t (f:=fun s => (s,x)) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
    (by simp)).hasDerivAt

theorem shift_x {ζ : ℂ} (d : ∀ x, γ (x+2*π) = γ x + ζ) :
    Function.Periodic (deriv γ) (2*π) := by
  intro x
  rw [← deriv_comp_add_const γ,(show (fun x => γ (x + 2*π)) =
    fun x => γ x + ζ from funext d),deriv_add_const]

variable (h : Past P Z)
include h

theorem Past.shift_t (p : t ≤ 0) : Function.Periodic (timeVector Z t) (2*π) := by
  intro x
  have u := uniqueDiffWithinAt_Iic t
  have r := ((velocity_at (h.smooth _ p x)).add_const (P:ℂ)).hasDerivWithinAt (s:=Iic t)
  have e : HasDerivWithinAt (fun s => Z s (x+2*π)) (timeVector Z t x) (Iic t) t :=
    r.congr (fun s i => h.shift _ ((mem_Iic.mp i).trans p) _) (h.shift _ p _)
  exact ((velocity_at (h.smooth _ p _)).hasDerivWithinAt.derivWithin u).symm.trans
    (e.derivWithin u)

theorem Past.cycle (p : t ≤ 0) : Function.Periodic (compensation Z t) (2*π) := by
  intro x
  simp only [compensation,h.shift_t p x,Flow.tangent,Flow.arcDerivative,Flow.speed,
    shift_x (h.shift _ p) x]

theorem Past.drift : Drift (holdLeft (compensation Z)) := by
  refine ⟨freeze ?_,fun _ => h.cycle (min_le_right ..)⟩
  intro t p x
  have v := h.smooth _ p x
  have c := partial_space v
  have n := h.regular _ p x
  have d := c.norm ℂ n
  have u : Flow.speed (Z t) x ≠ 0 := norm_ne_zero_iff.mpr n
  exact (ContDiffAt.inner ℝ ((d.inv u).smul c) (partial_time v)).neg.div d u

theorem Past.erase (p : t ≤ 0) (x : ℝ) :
    timeVector Z t x + holdLeft (compensation Z) t x • deriv (Z t) x =
      -Flow.force (Z t) x • Flow.normal (Z t) x := by
  have n := h.regular _ p x
  have u : Flow.speed (Z t) x ≠ 0 := norm_ne_zero_iff.mpr n
  have y := unit_split (Flow.tangent_unit (h.regular _ p) x) (timeVector Z t x)
  have e : inner ℝ (Flow.normal (Z t) x) (timeVector Z t x) = -Flow.force (Z t) x :=
    eq_neg_of_add_eq_zero_left (h.normal _ p x)
  rw [holdLeft,min_eq_left p,compensation,tangent_scale n,smul_smul,div_mul_cancel₀ _ u,
    neg_smul]
  rw [show Complex.I * Flow.tangent (Z t) x = Flow.normal (Z t) x from rfl,e] at y
  conv_lhs => lhs; rw [y]
  rw [add_comm,← add_assoc,neg_add_cancel,zero_add]

end

/-! ## Exact tangential cancellation in the outgoing parameter -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r t P D a x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

variable {A : Slice} {γ : ℝ → ℂ}
open Modulation


open ArcGauge NormalFlow
variable {b : ℝ} {q w p : ℝ → ℝ → ℝ} {i : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → ℝ → F}

namespace Run
variable (B : Run P)
theorem magnitude (z : ℂ) (t x : ℝ) :
    Flow.speed (B.curve z t) x = B.speed t := by
  rw [Flow.speed,(B.curve_d z t x).deriv,B.field_norm]

theorem erase (z : ℂ) (i : 0 < t) (x : ℝ) :
    timeVector (B.curve z) t x + B.advect t x • deriv (B.curve z t) x =
      -Flow.force (B.curve z t) x • Flow.normal (B.curve z t) x := by
  have e : B.advect t x * B.speed t = -(tangentRate (B.angle t) x / B.speed t ^ 3) := by
    rw [advect]
    field_simp [(B.pos t).ne']
  rw [timeVector,(B.physical_law z i x).deriv,tangent_scale (B.nonzero z t x),
    smul_smul,magnitude,e,neg_smul,neg_smul,sub_eq_add_neg,add_comm,← add_assoc,
    neg_add_cancel,zero_add]

end Run

end

end AffineCell

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.AffineCell.orders_of_rows
#print axioms MigrationGeometry.Carrier.AffineCell.Run.advect_rows
#print axioms MigrationGeometry.Carrier.AffineCell.Run.drift
#print axioms MigrationGeometry.Carrier.AffineCell.past_cut
#print axioms MigrationGeometry.Carrier.AffineCell.partial_space
#print axioms MigrationGeometry.Carrier.AffineCell.partial_time
#print axioms MigrationGeometry.Carrier.AffineCell.space_pull
#print axioms MigrationGeometry.Carrier.AffineCell.freeze
#print axioms MigrationGeometry.Carrier.AffineCell.Past.drift
#print axioms MigrationGeometry.Carrier.AffineCell.Past.erase
#print axioms MigrationGeometry.Carrier.AffineCell.Run.erase
