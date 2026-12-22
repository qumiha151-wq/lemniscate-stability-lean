import Migration.Carrier.Departure.AmplitudeRows

/-! # A complete norm for real-amplitude profiles with sharp product estimates -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section

open Frequency Evolution Evolution.Frozen LongPeriod CellFourier
variable {j m k : ℕ} {f : ℤ → ℂ}

open Wiener Assembly
variable {A B C : ℝ} {u v : ℝ → ℂ}

variable {p q : ℕ → ℝ → ℂ} {a b : ℕ → ℝ}

variable {F G : Profile} (h : Budget j F A) (g : Budget j G B)

def product {R : Type} [Semiring R] (p q : ℕ → R) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), p i * q (n-i)

theorem product_sum (h : Summable a) (g : Summable b) :
    HasSum (product a b) ((∑' m, a m)*(∑' m, b m)) :=
  hasSum_sum_range_mul_of_summable_norm h.norm g.norm

namespace Rows

variable (d : Rows j p a) (e : Rows j q b)
include d e

theorem product_rows : Rows j (product p q) (product a b) :=
  ⟨fun n => Row.combine _ (fun i _ => (d.good i).mul (e.good (n-i))),
    (product_sum d.sum e.sum).summable⟩

theorem product_eval : evaluate (product p q) = evaluate p * evaluate q := by
  funext y
  apply HasSum.tsum_eq
  apply (hasSum_sum_range_mul_of_summable_norm (d.abs y) (e.abs y)).congr_fun
  intro n
  rw [product,Finset.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have a := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [Pi.mul_apply]
  rw [mul_mul_mul_comm (var y^i),← pow_add,Nat.add_sub_of_le a]

end Rows

namespace Budget
include h

theorem nn : 0 ≤ A := by
  obtain ⟨p,a,d,_,k⟩ := h
  exact (tsum_nonneg d.positive).trans k

theorem point (y : Point) : ‖F y‖ ≤ A := by
  obtain ⟨p,a,d,rfl,k⟩ := h
  exact (d.point y).trans k

theorem mono (r : A ≤ C) : Budget j F C := by
  obtain ⟨p,a,d,v,k⟩ := h
  exact ⟨p,a,d,v,k.trans r⟩

include g

theorem mul : Budget j (F*G) (A*B) := by
  obtain ⟨p,a,d,rfl,k⟩ := h
  obtain ⟨q,b,e,rfl,l⟩ := g
  exact ⟨_,_,d.product_rows e,d.product_eval e,
    (product_sum d.sum e.sum).tsum_eq.trans_le
      (mul_le_mul k l (tsum_nonneg e.positive) ((tsum_nonneg d.positive).trans k))⟩

theorem add : Budget j (F+G) (A+B) := by
  obtain ⟨p,a,d,rfl,k⟩ := h
  obtain ⟨q,b,e,rfl,l⟩ := g
  refine ⟨p+q,a+b,⟨fun n => (d.good n).add (e.good n),d.sum.add e.sum⟩,?_,
    (d.sum.hasSum.add e.sum.hasSum).tsum_eq.trans_le (add_le_add k l)⟩
  funext y
  apply HasSum.tsum_eq
  exact ((d.value y).add (e.value y)).congr_fun fun i => mul_add ..

end Budget

end

/-! ## Finite powers, real projections and elementary operations -/

section

open Frequency Evolution Evolution.Frozen LongPeriod CellFourier
variable {j m k : ℕ} {f : ℤ → ℂ}

open Wiener Assembly
variable {A B C : ℝ} {u v : ℝ → ℂ}

variable {p q : ℕ → ℝ → ℂ} {a b : ℕ → ℝ}

variable {F G : Profile} (h : Budget j F A) (g : Budget j G B)

namespace Budget

theorem monomial (t : Row j u A) (m : ℕ) :
    Budget j (fun y => var y^m * u y.2) A := by
  let p := fun n : ℕ => if n = m then u else 0
  let a := fun n : ℕ => if n = m then A else 0
  have e : HasSum a A := hasSum_ite_eq m A
  refine ⟨p,a,⟨fun n => ?_,e.summable⟩,?_,e.tsum_eq.le⟩
  · by_cases l : n = m
    · simpa [p,a,l] using t
    simpa [p,a,l] using Row.zero j
  funext y
  rw [evaluate,tsum_eq_single m]
  · simp [p]
  intro i d
  simp [p,d]

theorem only_row (t : Row j u A) : Budget j (lift u) A := by
  simpa only [pow_zero,one_mul,lift] using! monomial t 0

theorem constant (j : ℕ) (z : ℂ) : Budget j (fun _ => z) ‖z‖ :=
  only_row (Row.constant j z)

theorem unit (j : ℕ) : Budget j 1 1 := by
  simpa using! constant j 1

theorem variable_bound (j : ℕ) : Budget j var 1 := by
  simpa using monomial (Row.constant j 1) 1

theorem zero (j : ℕ) : Budget j 0 0 := by
  simpa using! constant j 0

include h

theorem neg : Budget j (-F) A := by
  have r : Budget j (-1) 1 := by simpa using! constant j (-1)
  simpa using r.mul h

theorem sub (k : Budget j G B) : Budget j (F-G) (A+B) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem conjugate : Budget j (star F) A := by
  obtain ⟨p,a,d,rfl,k⟩ := h
  refine ⟨star p,a,⟨fun m => (d.good m).conjugate,d.sum⟩,?_,k⟩
  funext y
  apply HasSum.tsum_eq
  apply (Complex.conjCLE.toContinuousLinearMap.hasSum (d.value y)).congr_fun
  intro m
  change var y^m * conj (p m y.2) = conj (var y^m * p m y.2)
  rw [map_mul,map_pow,var,Complex.conj_ofReal]

theorem scalar (z : ℂ) : Budget j (fun x => z * F x) (‖z‖*A) :=
  (constant j z).mul h

theorem real : Budget j (fun y => ((F y).re:ℂ)) A := by
  convert (h.add h.conjugate).scalar ((2:ℂ)⁻¹) using 1
  · funext y
    change _ = (2:ℂ)⁻¹ * (F y + conj (F y))
    rw [Complex.add_conj]
    push_cast
    ring
  rw [norm_inv,Complex.norm_ofNat]
  ring

end Budget

end

/-! ## An isometric complete space for power series with weighted absolute spatial coefficients -/

section

open Frequency Evolution Evolution.Frozen LongPeriod CellFourier
variable {j m k : ℕ} {f : ℤ → ℂ}

open Wiener Assembly
variable {A B C : ℝ} {u v : ℝ → ℂ}

variable {p q : ℕ → ℝ → ℂ} {a b : ℕ → ℝ}

variable {F G : Profile} (h : Budget j F A) (g : Budget j G B)

abbrev Space := lp (fun _ : ℕ => Assembly.Space ℂ) 1

namespace Space

variable (j : ℕ) (X Y : Space)

def coeff (n : ℕ) := read wt j (X n)

def rows (n : ℕ) := field (coeff j X n)

def val := evaluate (rows j X)

theorem norm_sum : HasSum (fun n => ‖X n‖) ‖X‖ := by
  have a := (memℓp_gen_iff (p:=1) (by simp)).mp (lp.memℓp X)
  have b := lp.norm_eq_tsum_rpow (p:=1) (by simp) X
  simp only [ENNReal.toReal_one,one_div,inv_one,Real.rpow_one] at a b
  rw [b]
  exact a.hasSum

theorem row_sum (n : ℕ) : OrderSum wt j (coeff j X n) := (read_spec wt_weight j (X n)).1

theorem row_size (n : ℕ) : orderNorm wt j (coeff j X n) = ‖X n‖ := (read_spec wt_weight j (X n)).2

theorem valid : Rows j (rows j X) (fun n => ‖X n‖) := by
  refine ⟨fun n => ?_,(norm_sum X).summable⟩
  rw [← row_size j]
  exact row_field (row_sum j X n)

theorem controlled : Budget j (val j X) ‖X‖ :=
  ⟨_,_,valid j X,rfl,(norm_sum X).tsum_eq.le⟩

theorem read_bound (u : Budget j (val j X) A) : ‖X‖ ≤ A := by
  obtain ⟨p,a,d,e,w⟩ := u
  have r : ∀ n, ‖X n‖ ≤ a n := by
    intro n
    rw [← row_size j]
    apply row_read _ (row_sum j X n)
    rw [d.unique (valid j X) e] at d
    exact d.good n
  exact (hasSum_le r (norm_sum X) d.sum.hasSum).trans w

theorem coeff_sub (n : ℕ) :
    coeff j (X-Y) n = coeff j X n - coeff j Y n := read_sub wt j _ _

theorem val_sub : val j (X-Y) = val j X - val j Y := by
  have t : rows j (X-Y) = rows j X - rows j Y := by
    funext n x
    rw [rows,coeff_sub]
    exact field_sub (row_sum j X n) x (row_sum j Y n)
  rw [val,t]
  exact (valid j X).eval_sub (valid j Y)

theorem val_zero : val j 0 = 0 := by
  simpa using val_sub j (0 : Space) 0

end Space

end

/-! ## Every controlled profile has an unambiguous element of the complete coefficient space -/

section

open Frequency Evolution Evolution.Frozen LongPeriod CellFourier
variable {j m k : ℕ} {f : ℤ → ℂ}

open Wiener Assembly
variable {A B C : ℝ} {u v : ℝ → ℂ}

variable {p q : ℕ → ℝ → ℂ} {a b : ℕ → ℝ}

variable {F G : Profile} (h : Budget j F A) (g : Budget j G B)

namespace Space
variable {X Y : Space}

theorem inj (j : ℕ) : Function.Injective (val j) := by
  intro X Y e
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact le_antisymm (read_bound j (X-Y) (by rw [val_sub,e,sub_self]; exact Budget.zero j))
    (norm_nonneg _)

theorem pack_row (d : Row j u A) : ∃ x : Assembly.Space ℂ, field (read wt j x) = u ∧ ‖x‖ ≤ A := by
  obtain ⟨f,s,e,t⟩ := d.obtain
  obtain ⟨x,w⟩ := pack_exists wt_weight s
  exact ⟨x,by rw [w,e],by rwa [← (read_spec wt_weight j x).2,w]⟩

theorem exists_val (h : Budget j F A) : ∃ x : Space, val j x = F := by
  obtain ⟨p,a,d,rfl,_⟩ := h
  choose x w v using fun n => pack_row (d.good n)
  have s := d.sum.of_nonneg_of_le (fun n => norm_nonneg (x n)) v
  have b : Memℓp x 1 := by
    apply (memℓp_gen_iff (p:=1) (by simp)).mpr
    simpa only [ENNReal.toReal_one,Real.rpow_one] using s
  exact ⟨⟨x,b⟩,congrArg evaluate (funext w)⟩

open Classical in
def encode (j : ℕ) (F : Profile) : Space :=
  if t : ∃ x : Space, val j x = F then t.choose else 0

include h

theorem decode : val j (encode j F) = F := by
  rw [encode,dif_pos (exists_val h)]
  exact (exists_val h).choose_spec

theorem encode_size : ‖encode j F‖ ≤ A := read_bound j _ (by rwa [decode h])

include g in
theorem encode_sub : encode j (F-G) = encode j F - encode j G :=
  inj j (by rw [decode (h.sub g),val_sub,decode h,decode g])

end Space

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.Rows.product_eval
#print axioms MigrationGeometry.Carrier.Departure.Budget.mul
#print axioms MigrationGeometry.Carrier.Departure.Budget.add
#print axioms MigrationGeometry.Carrier.Departure.Budget.monomial
#print axioms MigrationGeometry.Carrier.Departure.Budget.conjugate
#print axioms MigrationGeometry.Carrier.Departure.Budget.real
#print axioms MigrationGeometry.Carrier.Departure.Space.controlled
#print axioms MigrationGeometry.Carrier.Departure.Space.read_bound
#print axioms MigrationGeometry.Carrier.Departure.Space.val_sub
#print axioms MigrationGeometry.Carrier.Departure.Space.exists_val
#print axioms MigrationGeometry.Carrier.Departure.Space.encode_size
#print axioms MigrationGeometry.Carrier.Departure.Space.encode_sub
