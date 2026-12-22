import Migration.Carrier.Wiener.WienerBounds

/-! # Conjugation, scalar coefficients and powers in the two time norms -/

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

variable {f g : Field a b}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Scale a b E}

def reflect (p : ℤ → Paths a b) (n : ℤ) := star (p (-n))

theorem incl_star (p : Paths a b) : ‖incl a b (star p)‖ = ‖incl a b p‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ?_)
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜:=ℂ) (p:=1) (timeMeasure a b) (star p),
    ContinuousMap.coeFn_toLp (𝕜:=ℂ) (p:=1) (timeMeasure a b) p] with x h k
  simp only [incl,h,k,ContinuousMap.star_apply,norm_star]

theorem reflected (h : ∀ y : Paths a b, ‖S.out (star y)‖ = ‖S.out y‖)
    (s : OrderSum (weight N) j p) :
    OrderSum (weight N) j (S.out ∘ reflect p) ∧
    orderNorm (weight N) j (S.out ∘ reflect p) = orderNorm (weight N) j (S.out ∘ p) := by
  have u := (Assembly.order_map (long_weight N).nn S.out s).1
  have d := (Equiv.neg ℤ).hasSum_iff.mpr u.hasSum
  have v : HasSum (fun i => weight N i ^ j * ‖S.out (reflect p i)‖)
      (orderNorm (weight N) j (S.out ∘ p)) := by
    refine d.congr_fun ?_
    intro i
    simp [reflect,weight,waveNo,h,neg_div]
  exact ⟨v.summable,v.tsum_eq⟩

theorem reflect_sum (s : OrderSum (weight N) j p) : OrderSum (weight N) j (reflect p) :=
  (reflected (S:=supScale a b) (fun y => norm_star y) s).1

theorem reflected_view (s : OrderSum (weight N) j p) :
    view N (reflect p) = star (view N p) := by
  funext y
  have u := Complex.conjCLE.toContinuousLinearMap.hasSum (value_sum y.1 y.2 s)
  apply HasSum.tsum_eq
  apply ((Equiv.neg ℤ).hasSum_iff.mpr u).congr_fun
  intro i
  symm
  change conj (p (-i) y.1 * tone (waveNo N (-i)) y.2) = conj (p (-i) y.1) * tone (waveNo N i) y.2
  simp [map_mul,tone_conj,waveNo,neg_div]

theorem Bound.conjugate (w : Bound N j S f A)
    (h : ∀ y : Paths a b, ‖S.out (star y)‖ = ‖S.out y‖) : Bound N j S (star f) A := by
  obtain ⟨p,s,rfl,d⟩ := w
  exact ⟨_,reflect_sum s,reflected_view s,(reflected h s).2.trans_le d⟩

theorem Bound.cap_star (w : Cap N j f A) : Cap N j (star f) A :=
  w.conjugate (fun y => norm_star y)

theorem Bound.mass_star (w : Mass N j f A) : Mass N j (star f) A :=
  w.conjugate incl_star

end

/-! ## Constants and finite powers in the physical supremum algebra -/

section

open Frequency Evolution LongPeriod CellFourier
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {A B C D : ℝ}

variable {f g : Field a b}

theorem Bound.cap_const (N : ℤ) (j : ℕ) (c : ℂ) : Cap N j (fun _ : Cylinder a b => c) ‖c‖ := by
  let y : Paths a b := ContinuousMap.const _ c
  let z : ℤ → Paths a b := fun i => if i = 0 then y else 0
  have e : HasSum (fun i => weight N i ^ j * ‖z i‖) ‖y‖ := by
    refine (hasSum_ite_eq (0:ℤ) ‖y‖).congr_fun ?_
    intro i
    by_cases b : i = 0 <;> simp [z,b,weight,waveNo]
  refine ⟨z,e.summable,?_,e.tsum_eq.trans_le ?_⟩
  · funext w
    apply HasSum.tsum_eq
    refine (hasSum_ite_eq (0:ℤ) c).congr_fun ?_
    intro i
    by_cases b : i = 0 <;> simp [z,b,y,waveNo,tone_zero]
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun _ => le_rfl)

theorem Bound.one (N : ℤ) (j : ℕ) : Cap N j (1 : Field a b) 1 := by
  have t := cap_const (a:=a) (b:=b) N j 1
  rw [norm_one] at t
  exact t

theorem Bound.cap_pow (h : Cap N j f A) (m : ℕ) : Cap N j (f^m) (A^m) := by
  induction m with
  | zero => simpa using (one (a:=a) (b:=b) N j)
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h

theorem Bound.cap_sum {ι : Type*} [Fintype ι] {F : ι → Field a b}
    (h : ∀ i, Cap N j (F i) A) : Cap N j (∑ i, F i) (Fintype.card ι*A) := by
  simpa using Bound.combine Finset.univ (K:=fun _ => A) (fun i _ => h i)

end

end Wiener

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Wiener.Bound.cap_star
#print axioms MigrationGeometry.Carrier.Wiener.Bound.mass_star
#print axioms MigrationGeometry.Carrier.Wiener.Bound.cap_const
#print axioms MigrationGeometry.Carrier.Wiener.Bound.cap_pow
