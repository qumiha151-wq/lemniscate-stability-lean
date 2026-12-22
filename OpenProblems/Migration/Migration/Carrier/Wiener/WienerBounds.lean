import Migration.Carrier.Reconstruction.GeometricInverse

/-! # Physical Wiener bounds on the long cylinder with both time norms -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Wiener

section

open Frequency Evolution LongPeriod CellFourier
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {A B C D : ℝ}

abbrev Cylinder (a b : ℝ) := Icc a b × ℝ
abbrev Field (a b : ℝ) := Cylinder a b → ℂ

def view (N : ℤ) (p : ℤ → Paths a b) : Field a b := fun y => value N p y.1 y.2

theorem recover (n : 0 < N) (s : OrderSum (weight N) j p) (τ : Icc a b) (m : ℤ) :
    cf 0 (fun t => view N p (τ,(N:ℝ)*t)) m = p m τ := by
  have d : Summable (fun k => ‖p k τ‖) :=
    (Reconstruction.absolute s).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => ContinuousMap.norm_coe_le_norm _ _)
  have w (t : ℝ) : HasSum (fun k => p k τ * Frequency.mode 0 k t)
      (view N p (τ,(N:ℝ)*t)) := by
    refine (value_sum τ _ s).congr_fun ?_
    intro k
    rw [tone_scaled,inv_mul_cancel_left₀ (by positivity : (N:ℝ) ≠ 0)]
  have c : Continuous (fun x => conj (Frequency.mode 0 m x)) := (mode_cont 0 m).star
  have u := avg_product d c (mode_cont 0) (mode_norm 0) w
  have h (f : ℝ → ℂ) : avg (fun x => f x * conj (Frequency.mode 0 m x)) = cf 0 f m := by
    unfold cf
    exact congrArg avg (funext fun _ => mul_comm ..)
  simp only [h,cf_mode] at u
  rw [← u.tsum_eq,tsum_eq_single m]
  · simp
  intro k e
  simp [Pi.single_eq_of_ne (Ne.symm e)]

theorem unique (n : 0 < N) (s : OrderSum (weight N) j p) (v : OrderSum (weight N) k q)
    (h : view N p = view N q) : p = q := by
  funext m
  ext τ
  rw [← recover n s,← recover n v,h]

end

/-! ## The evaluation map preserves the coefficient operations -/

section

open Frequency Evolution LongPeriod CellFourier
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {A B C D : ℝ}

variable {f g : Field a b}

theorem view_add (s : OrderSum (weight N) j p) (t : OrderSum (weight N) k q) :
    view N (p+q) = view N p + view N q :=
  funext fun y => value_add y.1 y.2 s t

theorem view_sub (s : OrderSum (weight N) j p) (t : OrderSum (weight N) k q) :
    view N (p-q) = view N p - view N q :=
  funext fun y => value_sub y.1 y.2 s t

theorem view_smul (N : ℤ) (p : ℤ → Paths a b) (z : ℂ) :
    view N (z • p) = z • view N p :=
  funext fun y => value_smul y.1 y.2 p z

theorem view_mul (s : OrderSum (weight N) j p) (t : OrderSum (weight N) j q) :
    view N (CellFourier.times (supTimes a b) p q) = view N p * view N q := by
  funext y
  have l := y.1.property.1.trans y.1.property.2
  have w {p : ℤ → Paths a b} (h : OrderSum (weight N) j p) :
      Represents N p (Reconstruction.signal N l p) := by
    intro τ x
    rw [Reconstruction.signal_eq]
    exact value_sum τ x h
  have m := (product_value s t (w s) (w t)).eval y.1 y.2
  simp only [Reconstruction.signal_eq] at m
  exact m

theorem view_zero (N : ℤ) : view (a:=a) (b:=b) N 0 = 0 := by
  funext y
  simp [view,value]

end

/-! ## Wiener estimates of actual functions for an arbitrary time scale -/

section

open Frequency Evolution LongPeriod CellFourier
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {A B C D : ℝ}

variable {f g : Field a b}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Scale a b E}

def Bound (N : ℤ) (j : ℕ) (S : Scale a b E) (f : Field a b) (A : ℝ) :=
  ∃ p : ℤ → Paths a b, OrderSum (weight N) j p ∧ view N p = f ∧
    orderNorm (weight N) j (S.out ∘ p) ≤ A

abbrev Cap (N : ℤ) (j : ℕ) (f : Field a b) (A : ℝ) := Bound N j (supScale a b) f A
abbrev Mass (N : ℤ) (j : ℕ) (f : Field a b) (A : ℝ) := Bound N j (massScale a b) f A

namespace Bound

theorem nn (h : Bound N j S f A) : 0 ≤ A := by
  obtain ⟨_,_,_,e⟩ := h
  exact (norm_nn (long_weight N).nn _ _).trans e

theorem enlarge (h : Bound N j S f A) (d : A ≤ B) : Bound N j S f B := by
  obtain ⟨p,s,w,e⟩ := h
  exact ⟨p,s,w,e.trans d⟩

theorem read (h : Bound N j S (view N p) A) (n : 0 < N) (s : OrderSum (weight N) k p) :
    orderNorm (weight N) j (S.out ∘ p) ≤ A := by
  obtain ⟨q,t,w,e⟩ := h
  rwa [← unique n t s w]

theorem zero (N : ℤ) (j : ℕ) (S : Scale a b E) : Bound N j S 0 0 := by
  refine ⟨0,?_,view_zero N,?_⟩
  · simp [OrderSum]
  simp [orderNorm]

theorem add (h : Bound N j S f A) (u : Bound N j S g B) : Bound N j S (f+g) (A+B) := by
  obtain ⟨p,s,rfl,d⟩ := h
  obtain ⟨q,v,rfl,e⟩ := u
  have r := long_weight N
  have w := (Center.order_add r (Assembly.order_map r.nn S.out s).1
    (Assembly.order_map r.nn S.out v).1).2
  refine ⟨p+q,(Center.order_add r s v).1,view_add s v,?_⟩
  rw [show S.out ∘ (p+q) = S.out ∘ p + S.out ∘ q by ext i; simp]
  exact w.trans (add_le_add d e)

theorem smul (h : Bound N j S f A) (z : ℂ) : Bound N j S (z • f) (‖z‖*A) := by
  obtain ⟨p,s,rfl,d⟩ := h
  have e := PhaseLinear.order_ratio (g:=z • p) s (fun i => norm_smul z (p i))
  have w := PhaseLinear.order_ratio (g:=z • (S.out ∘ p))
    (Assembly.order_map (long_weight N).nn S.out s).1 (fun i => norm_smul z (S.out (p i)))
  refine ⟨z • p,e.1,view_smul _ _ _,?_⟩
  rw [show S.out ∘ (z • p) = z • (S.out ∘ p) by ext i; simp,w.2]
  exact mul_le_mul_of_nonneg_left d (norm_nonneg _)

theorem neg (h : Bound N j S f A) : Bound N j S (-f) A := by
  simpa using h.smul (-1)

theorem sub (h : Bound N j S f A) (u : Bound N j S g B) : Bound N j S (f-g) (A+B) := by
  rw [sub_eq_add_neg]
  exact h.add u.neg

end Bound

end

/-! ## Multiplication and pointwise estimates in the two physical norms -/

section

open Frequency Evolution LongPeriod CellFourier
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {A B C D : ℝ}

variable {f g : Field a b}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Scale a b E}

theorem Bound.times [CompleteSpace E] (T : Times S) (h : Cap N j f A) (u : Bound N j S g B) :
    Bound N j S (f*g) (A*B) := by
  have d := h.nn
  obtain ⟨p,s,rfl,r⟩ := h
  obtain ⟨q,t,rfl,e⟩ := u
  have v := (times_bound T s (Assembly.order_map (long_weight N).nn S.out t).1).2.2
  refine ⟨_,(times_bound (supTimes a b) s t).2.1,view_mul s t,?_⟩
  rw [times_map T s t]
  exact v.trans (mul_le_mul r e (norm_nn (long_weight N).nn _ _) d)

theorem Bound.mul (h : Cap N j f A) (u : Cap N j g B) : Cap N j (f*g) (A*B) :=
  Bound.times (supTimes a b) h u

theorem Bound.localize (h : Cap N j f A) (u : Mass N j g B) : Mass N j (f*g) (A*B) :=
  Bound.times (massTimes a b) h u

theorem Bound.point (h : Cap N j f A) (y : Cylinder a b) : ‖f y‖ ≤ A := by
  obtain ⟨p,s,rfl,r⟩ := h
  exact (value_bound y.1 y.2 s).trans r

theorem Bound.expansion {f : ℝ → ℝ → ℂ} (h : Expansion N j p f A) :
    Cap N j (fun y : Cylinder a b => f y.1 y.2) A :=
  ⟨p,h.sum,funext fun y => h.value.eval y.1 y.2,h.bound⟩

theorem Bound.combine {ι : Type*} (s : Finset ι) {F : ι → Field a b} {K : ι → ℝ}
    (h : ∀ i ∈ s, Bound N j S (F i) (K i)) : Bound N j S (∑ i ∈ s, F i) (∑ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bound.zero N j S
  | @insert i s z ih =>
    rw [Finset.sum_insert z,Finset.sum_insert z]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun k u => h k (Finset.mem_insert_of_mem u))

end

end Wiener

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Wiener.recover
#print axioms MigrationGeometry.Carrier.Wiener.unique
#print axioms MigrationGeometry.Carrier.Wiener.view_mul
#print axioms MigrationGeometry.Carrier.Wiener.Bound.read
#print axioms MigrationGeometry.Carrier.Wiener.Bound.add
#print axioms MigrationGeometry.Carrier.Wiener.Bound.sub
#print axioms MigrationGeometry.Carrier.Wiener.Bound.smul
#print axioms MigrationGeometry.Carrier.Wiener.Bound.times
#print axioms MigrationGeometry.Carrier.Wiener.Bound.point
#print axioms MigrationGeometry.Carrier.Wiener.Bound.combine
