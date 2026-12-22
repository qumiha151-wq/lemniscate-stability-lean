import Migration.Carrier.Reconstruction.SignalRegularity

/-! # The physical plane and normal fields have the required space and time derivatives -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Reconstruction

section

open Frequency Evolution LongPeriod CellFourier
variable {N : ℤ} {a b t : ℝ} {j k r : ℕ} {p q : ℤ → Paths a b}
  (l : a ≤ b) (x : ℝ)

open Assembly
variable {L : ℝ} (v : Vertical N (supScale a b) j p q L)

theorem real_derivative {f : ℝ → ℂ} {z : ℂ} (d : HasDerivAt f z t) :
    HasDerivAt (fun s => (f s).re) z.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t d

def height (N : ℤ) (l : a ≤ b) (p : ℤ → Paths a b) (r : ℕ) (t x : ℝ) :=
  (signal N l (scalarTerm N r p) t x).re

include v

theorem height_sum (h : r ≤ 4) : OrderSum (weight N) j (scalarTerm N r p) :=
  (scalar_bound h v.space).1

theorem height_joint (h : r ≤ 4) : Continuous (Function.uncurry (height N l p r)) :=
  Complex.continuous_re.comp (signal_joint l (height_sum v h))

theorem height_space (h : r < 4) (t x : ℝ) :
    HasDerivAt (height N l p r t) (height N l p (r+1) t x) x :=
  real_derivative (signal_space l x (height_sum v h.le) (height_sum v h) t)

def micro (v : Vertical N (supScale a b) j p q L) (l : a ≤ b) (t : ℝ) : Jet where
  v := height N l p 0 t
  u := height N l p 1 t
  w := height N l p 2 t
  z := height N l p 3 t
  r := height N l p 4 t
  dv := height_space l v (by decide) t
  du := height_space l v (by decide) t
  dw := height_space l v (by decide) t
  dz := height_space l v (by decide) t
  cr := (height_joint l v le_rfl).comp (f := fun y => (t,y)) (continuous_const.prodMk continuous_id)

theorem micro_time (h : t ∈ Ioo a b) :
    HasDerivAt (fun t => (micro v l t).v x) (signal N l q t x).re t := by
  change HasDerivAt (fun t => (signal N l (scalarTerm N 0 p) t x).re) _ _
  rw [scalar_zero]
  exact real_derivative (signal_time l x v.continuous v.time v.motion h)

theorem micro_at (τ : Icc a b) :
    Modulation.Vertical.entries (micro v l τ) x (signal N l q τ x).re = jetV N p q τ x := by
  simp only [micro,Modulation.Vertical.entries,height,jetV,realJet,signal_eq]

end

/-! ## Spatial and temporal derivatives of the two physical components -/

section

open Frequency Evolution LongPeriod CellFourier
variable {N : ℤ} {a b t : ℝ} {j k r : ℕ} {p q : ℤ → Paths a b}
  (l : a ≤ b) (x : ℝ)

open Assembly TwoModes Macro
variable {C η : ℝ} {y z : Slot → Paths a b}

def horizontal (N : ℤ) (l : a ≤ b) (y : Slot → Paths a b) (r : ℕ) (t x : ℝ) :=
  cart (fun i => signal N l (planeTerm N r i y) t x)

theorem horizontal_at (N : ℤ) (y : Slot → Paths a b) (r : ℕ) (τ : Icc a b) :
    horizontal N l y r τ x = planeJet N r y τ x := by
  simp only [horizontal,signal_eq]
  rfl

theorem horizontal_cont (s : OrderSum (bandSize N) j (jets N r y)) :
    Continuous (Function.uncurry (horizontal N l y r)) := by
  have c (i) : Continuous (Function.uncurry (signal N l (planeTerm N r i y))) :=
    signal_joint l (component_bound s i).1
  exact (Complex.continuous_ofReal.comp (Complex.continuous_re.comp (c false))).add
    ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp (c true))).mul continuous_const)

theorem horizontal_space (s : OrderSum (bandSize N) j (jets N r y))
    (u : OrderSum (bandSize N) k (jets N (r+1) y)) (t x : ℝ) :
    HasDerivAt (horizontal N l y r t) (horizontal N l y (r+1) t x) x := by
  have h (i) := (real_derivative (signal_space l x
    (p:=CellFourier.component y i) (r:=r) (component_bound s i).1 (component_bound u i).1 t)).ofReal_comp
  exact (h false).add ((h true).mul_const Complex.I)

theorem horizontal_time (s : OrderSum (bandSize N) j (jets N r y))
    (u : OrderSum (bandSize N) k (jets N r z))
    (w : ∀ i, Evolves (y i) (incl a b (z i))) (h : t ∈ Ioo a b) :
    HasDerivAt (fun t => horizontal N l y r t x) (horizontal N l z r t x) t := by
  have d (i) := (real_derivative (mixed_time l x (r:=r)
    (p:=CellFourier.component y i) (q:=CellFourier.component z i)
    (component_bound s i).1 (component_bound u i).1 (fun m => w (i,m)) h)).ofReal_comp
  exact (d false).add ((d true).mul_const Complex.I)

end

/-! ## The regularity domain furnished by the common inverse -/

section

open Frequency Evolution LongPeriod CellFourier
variable {N : ℤ} {a b t : ℝ} {j k r : ℕ} {p q : ℤ → Paths a b}
  (l : a ≤ b) (x : ℝ)

open Assembly TwoModes Macro
variable {C η : ℝ} {y z : Slot → Paths a b}

structure Domain (N : ℤ) (j : ℕ) (y z : Slot → Paths a b) : Prop where
  space : ∀ r ≤ 6, OrderSum (bandSize N) j (jets N r y)
  time : ∀ r ≤ 4, OrderSum (bandSize N) j (jets N r z)
  motion : ∀ i, Evolves (y i) (incl a b (z i))

theorem domain (w : Planar N (supScale a b) j η y z C)
    (p : ∀ r ≤ 4, OrderSum (bandSize N) j (jets N r y)) : Domain N j y z where
  time r h := (w.time r h).1
  motion := w.motion
  space r h := by
    by_cases k : r ≤ 4
    · exact p r k
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ r by omega)
    exact (w.space s (by omega)).1

theorem plane_domain {F : Output a b (Paths a b)} {G : Output a b (Data a b)}
    {P : Law a b (Paths a b)} {M : Law a b (Data a b)} {L J : ℝ}
    (e : Inverse N P M F G j η C L J) (s : OrderSum (weight N) j p) :
    Domain N j (F.y p) (F.z p) := by
  obtain ⟨w,_,_⟩ := e.sup s
  apply domain w
  intro r u
  rw [(e.common s).1]
  exact ((e.peak (Assembly.order_map (long_weight N).nn (incl a b) s).1).1 r u).1

variable (d : Domain N j y z)
include d

theorem derivative (s : r < 6) (t : ℝ) :
    deriv (horizontal N l y r t) = horizontal N l y (r+1) t :=
  funext fun x => (horizontal_space l (d.space r s.le) (d.space _ s) t x).deriv

theorem time_derivative (h : t ∈ Ioo a b) (s : r ≤ 4) (x : ℝ) :
    Modulation.dt (horizontal N l y r) t x = horizontal N l z r t x :=
  (horizontal_time l x (d.space r (by omega)) (d.time r s) d.motion h).deriv

end

/-! ## Temporal traces of the spatial derivatives through order six -/

section

open Frequency Evolution LongPeriod CellFourier
variable {N : ℤ} {a b t : ℝ} {j k r : ℕ} {p q : ℤ → Paths a b}
  (l : a ≤ b) (x : ℝ)

open Assembly TwoModes Macro
variable {C η : ℝ} {y z : Slot → Paths a b}

variable (d : Domain N j y z)
include d

theorem da_eq (s : r < 6) :
    Modulation.da (horizontal N l y r) = horizontal N l y (r+1) :=
  funext fun t => derivative l d s t

theorem high_at (τ : Icc a b) (h : (τ:ℝ) ∈ Ioo a b) :
    Modulation.Horizontal.extra (horizontal N l y 0) τ x = jetH N y z τ x := by
  unfold Modulation.Horizontal.extra Modulation.Horizontal.drive
  simp only [derivative l d (r:=0) (by decide),derivative l d (r:=1) (by decide),
    derivative l d (r:=2) (by decide),derivative l d (r:=3) (by decide),
    derivative l d (r:=4) (by decide),derivative l d (r:=5) (by decide),
    da_eq l d (r:=0) (by decide),da_eq l d (r:=1) (by decide), Nat.reduceAdd,
    time_derivative l d h (r:=1) (by decide),time_derivative l d h (r:=2) (by decide),
    horizontal_at,jetH]

theorem applies {L : ℝ} (v : Assembly.Vertical N (supScale a b) j p q L)
    (R : Modulation.Remainders) (Y : ℝ → ℝ → ℂ) (τ : Icc a b) (h : (τ:ℝ) ∈ Ioo a b) :
    R.value Y (horizontal N l y 0) (micro v l) (signal N l q τ x).re (N:ℝ)⁻¹ τ x =
    realLaw R Y N y z p q τ x := by
  rw [← variation_formula,micro_at l x v,high_at l x d τ h,da_eq l d (by decide),
    da_eq l d (by decide),time_derivative l d h (by decide)]
  simp only [horizontal_at]
  rfl

end

end Reconstruction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Reconstruction.height_joint
#print axioms MigrationGeometry.Carrier.Reconstruction.micro_time
#print axioms MigrationGeometry.Carrier.Reconstruction.micro_at
#print axioms MigrationGeometry.Carrier.Reconstruction.horizontal_cont
#print axioms MigrationGeometry.Carrier.Reconstruction.horizontal_space
#print axioms MigrationGeometry.Carrier.Reconstruction.horizontal_time
#print axioms MigrationGeometry.Carrier.Reconstruction.plane_domain
#print axioms MigrationGeometry.Carrier.Reconstruction.time_derivative
#print axioms MigrationGeometry.Carrier.Reconstruction.high_at
#print axioms MigrationGeometry.Carrier.Reconstruction.applies
