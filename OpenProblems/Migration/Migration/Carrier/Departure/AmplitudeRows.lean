import Migration.Carrier.Departure.ClassicalInverse
import Migration.Carrier.Wiener.WienerScalars

/-! # Spatial Fourier coefficients and uniqueness from one-sided amplitude values -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section

open Frequency Evolution Evolution.Frozen LongPeriod CellFourier
variable {j m k : ℕ} {f g : ℤ → ℂ} (s : OrderSum wt j f)
  (x : ℝ)

open Wiener Assembly
variable {A B C : ℝ} {u v : ℝ → ℂ}

def Row (j : ℕ) (u : ℝ → ℂ) (A : ℝ) :=
  Cap 1 j (fun y : Cylinder 0 0 => u y.2) A

theorem row_field (s : OrderSum wt j f) : Row j (field f) (orderNorm wt j f) :=
  ⟨stripe f,stripe_order s,funext fun y => stripe_value y.2 f y.1,(stripe_size j f).le⟩

theorem stripe_eq (p : ℤ → Paths 0 0) : p = stripe (fun n => p n instant) := by
  funext n
  apply ContinuousMap.ext
  intro τ
  have e : τ = instant := Subtype.ext (le_antisymm τ.property.2 τ.property.1)
  rw [e]
  rfl

theorem Row.obtain (r : Row j u A) : ∃ f : ℤ → ℂ, OrderSum wt j f ∧ field f = u ∧
    orderNorm wt j f ≤ A := by
  obtain ⟨p,s,e,t⟩ := r
  let f := fun n => p n instant
  have z : p = stripe f := stripe_eq p
  rw [z] at s e
  refine ⟨f,by simpa only [OrderSum,unit_weight,stripe_norm] using s,?_,?_⟩
  · funext x
    rw [← stripe_value x f instant]
    exact congrFun e (instant,x)
  change orderNorm _ _ p ≤ A at t
  rwa [z,stripe_size] at t

theorem field_inj (s : OrderSum wt j f) (t : OrderSum wt j g) (e : field f = field g) : f = g := by
  have l : stripe f = stripe g := by
    apply Wiener.unique (by decide) (stripe_order s) (stripe_order t)
    funext y
    rw [view,view,stripe_value,stripe_value,e]
  exact funext fun n => congrArg (fun p : Paths 0 0 => p instant) (congrFun l n)

theorem row_read (r : Row j (field f) A) (s : OrderSum wt j f) : orderNorm wt j f ≤ A := by
  obtain ⟨g,t,e,h⟩ := r.obtain
  rwa [field_inj t s e] at h

theorem row_known (h : SmoothCell u) (j : ℕ) : ∃ A, 0 ≤ A ∧ Row j u A := by
  have s : OrderSum wt j (cf 0 u) := (smooth_fast h.cyc h.smooth).summable _
  have e : field (cf 0 u) = u := funext fun x => (smooth_sum h x).tsum_eq
  exact ⟨_,norm_nn wt_weight.nn j (cf 0 u),by simpa only [e] using row_field s⟩

end

/-! ## Absolute spatial bounds and finite products -/

section

open Frequency Evolution Evolution.Frozen LongPeriod CellFourier
variable {j m k : ℕ} {f g : ℤ → ℂ} (s : OrderSum wt j f)
  (x : ℝ)

open Wiener Assembly
variable {A B C : ℝ} {u v : ℝ → ℂ}

namespace Row

theorem nn (r : Row j u A) : 0 ≤ A := Wiener.Bound.nn r

theorem point (r : Row j u A) (x : ℝ) : ‖u x‖ ≤ A := Wiener.Bound.point r (instant,x)

theorem zero (j : ℕ) : Row j 0 0 := Wiener.Bound.zero 1 j (supScale 0 0)

theorem constant (j : ℕ) (z : ℂ) : Row j (fun _ => z) ‖z‖ := Wiener.Bound.cap_const 1 j z

theorem conjugate (r : Row j u A) : Row j (star u) A := Wiener.Bound.cap_star r

theorem neg (r : Row j u A) : Row j (-u) A := Wiener.Bound.neg r

theorem add (r : Row j u A) (s : Row j v B) : Row j (u+v) (A+B) := Wiener.Bound.add r s

theorem mul (r : Row j u A) (s : Row j v B) : Row j (u*v) (A*B) := Wiener.Bound.mul r s

theorem combine {ι : Type} {F : ι → ℝ → ℂ} {K : ι → ℝ} (t : Finset ι)
    (h : ∀ i ∈ t, Row j (F i) (K i)) : Row j (∑ i ∈ t, F i) (∑ i ∈ t, K i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero j
  | @insert i t z ih =>
    rw [Finset.sum_insert z,Finset.sum_insert z]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun k u => h k (Finset.mem_insert_of_mem u))

end Row

end

/-! ## Absolutely convergent series of periodic spatial functions -/

section

open Frequency Evolution Evolution.Frozen LongPeriod CellFourier
variable {j m k : ℕ} {f g : ℤ → ℂ} (s : OrderSum wt j f)
  (x : ℝ)

open Wiener Assembly
variable {A B C : ℝ} {u v : ℝ → ℂ}

variable {p q : ℕ → ℝ → ℂ} {a b : ℕ → ℝ}

abbrev Amplitude := Ioc (0:ℝ) 1
abbrev Point := Amplitude × ℝ
abbrev Profile := Point → ℂ

def var (y : Point) : ℂ := ((y.1:ℝ):ℂ)
def lift (u : ℝ → ℂ) : Profile := fun y => u y.2

def evaluate (p : ℕ → ℝ → ℂ) : Profile :=
  fun y => ∑' m, var y ^ m * p m y.2

theorem var_ne (y : Point) : var y ≠ 0 :=
  Complex.ofReal_ne_zero.mpr y.1.property.1.ne'

theorem var_le (y : Point) : ‖var y‖ ≤ 1 := by
  rw [var,Complex.norm_real,Real.norm_of_nonneg y.1.property.1.le]
  exact y.1.property.2

structure Rows (j : ℕ) (p : ℕ → ℝ → ℂ) (a : ℕ → ℝ) : Prop where
  good : ∀ m, Row j (p m) (a m)
  sum : Summable a

def Budget (j : ℕ) (F : Profile) (A : ℝ) :=
  ∃ p a, Rows j p a ∧ evaluate p = F ∧ ∑' m, a m ≤ A

namespace Rows
variable (h : Rows j p a) (y : Point)
include h

theorem positive (m : ℕ) : 0 ≤ a m := (h.good m).nn

theorem bound (m : ℕ) : ‖var y ^ m * p m y.2‖ ≤ a m := by
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (var_le y))).trans
    ((h.good m).point y.2)

theorem abs : Summable (fun m => ‖var y ^ m * p m y.2‖) :=
  h.sum.of_nonneg_of_le (fun _ => norm_nonneg _) (h.bound y)

theorem value : HasSum (fun m => var y ^ m * p m y.2) (evaluate p y) :=
  (h.abs y).of_norm.hasSum

theorem point : ‖evaluate p y‖ ≤ ∑' m, a m :=
  (norm_tsum_le_tsum_norm (h.abs y)).trans ((h.abs y).tsum_le_tsum (h.bound y) h.sum)

end Rows

end

/-! ## Recover every amplitude coefficient from real positive amplitudes only -/

section

open Frequency Evolution Evolution.Frozen LongPeriod CellFourier
variable {j m k : ℕ} {f : ℤ → ℂ}

open Wiener Assembly
variable {A B C : ℝ} {u v : ℝ → ℂ}

variable {p q : ℕ → ℝ → ℂ} {a b : ℕ → ℝ}

def tail (p : ℕ → ℝ → ℂ) (m : ℕ) := p (m+1)

namespace Rows
variable (h : Rows j p a) (g : Rows j q b)
include h

theorem next : Rows j (tail p) (fun m => a (m+1)) :=
  ⟨fun m => h.good (m+1),(summable_nat_add_iff 1).mpr h.sum⟩

theorem head (y : Point) : evaluate p y = p 0 y.2 + var y * evaluate (tail p) y := by
  rw [evaluate,((h.value y).summable).tsum_eq_zero_add]
  simp only [pow_zero,one_mul,evaluate,tail,pow_succ',mul_assoc,tsum_mul_left]

theorem vanishing (e : evaluate p = 0) : p 0 = 0 ∧ evaluate (tail p) = 0 := by
  have d (y : Point) : p 0 y.2 + var y * evaluate (tail p) y = 0 :=
    (h.head y).symm.trans (congrFun e y)
  have c : p 0 = 0 := by
    funext x
    apply norm_eq_zero.mp
    let K := ∑' m, a (m+1)
    have t : Tendsto (fun r : ℝ => r*K) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const K
    refine le_antisymm (ge_of_tendsto t ?_) (norm_nonneg _)
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (zero_lt_one : (0:ℝ)<1) : ∀ᶠ r in 𝓝 (0:ℝ), r < 1).filter_mono nhdsWithin_le_nhds] with r l u
    let y : Point := (⟨r,l,u.le⟩,x)
    have v : p 0 x = -(var y * evaluate (tail p) y) := eq_neg_of_add_eq_zero_left (d y)
    rw [v,norm_neg,norm_mul,var,Complex.norm_real,Real.norm_of_nonneg y.1.property.1.le]
    exact mul_le_mul_of_nonneg_left (h.next.point y) y.1.property.1.le
  refine ⟨c,funext fun y => ?_⟩
  have t := d y
  rw [c,Pi.zero_apply,zero_add] at t
  exact (mul_eq_zero.mp t).resolve_left (var_ne y)

theorem all_zero (e : evaluate p = 0) (m : ℕ) : p m = 0 := by
  induction m generalizing p a with
  | zero => exact (h.vanishing e).1
  | succ m ih => exact ih h.next (h.vanishing e).2

include g

theorem sub : Rows j (p-q) (a+b) :=
  ⟨fun m => by simpa only [sub_eq_add_neg,Pi.add_apply,Pi.neg_apply] using (h.good m).add (g.good m).neg,
    h.sum.add g.sum⟩

theorem eval_sub : evaluate (p-q) = evaluate p - evaluate q := by
  funext y
  apply HasSum.tsum_eq
  exact ((h.value y).sub (g.value y)).congr_fun fun n => mul_sub ..

theorem unique (e : evaluate p = evaluate q) : p = q := by
  apply sub_eq_zero.mp
  exact funext ((h.sub g).all_zero (by rw [h.eval_sub g,e,sub_self]))

end Rows

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.row_field
#print axioms MigrationGeometry.Carrier.Departure.Row.obtain
#print axioms MigrationGeometry.Carrier.Departure.field_inj
#print axioms MigrationGeometry.Carrier.Departure.row_read
#print axioms MigrationGeometry.Carrier.Departure.row_known
#print axioms MigrationGeometry.Carrier.Departure.Row.point
#print axioms MigrationGeometry.Carrier.Departure.Row.mul
#print axioms MigrationGeometry.Carrier.Departure.Row.combine
#print axioms MigrationGeometry.Carrier.Departure.var_le
#print axioms MigrationGeometry.Carrier.Departure.Rows.value
#print axioms MigrationGeometry.Carrier.Departure.Rows.point
#print axioms MigrationGeometry.Carrier.Departure.Rows.head
#print axioms MigrationGeometry.Carrier.Departure.Rows.vanishing
#print axioms MigrationGeometry.Carrier.Departure.Rows.unique
