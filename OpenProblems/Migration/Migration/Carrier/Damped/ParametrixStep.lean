import Migration.Carrier.Damped.ProductEstimates

/-! # A finite recursive parametrix with a controlled commutator error -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Damped

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {f g u v : Wiener.Field a b}

variable {c w z : Wiener.Field a b} {l : a ≤ b}
  {A B D : ℝ}


variable (x : Solves l d L (1-c) f u) (y : Solves l d L (1-c) g v)

theorem Time.add (p : Time l u f) (q : Time l v g) : Time l (u+v) (f+g) :=
  fun t m x => (p t m x).add (q t m x)

theorem Time.mul (p : Time l u f) (q : Time l v g) : Time l (u*v) (f*v+u*g) :=
  fun t m x => (p t m x).mul (q t m x)

theorem Solves.add (p : Solves l d L z f u) (q : Solves l d L z g v) :
    Solves l d L z (f+g) (u+v) := by
  refine ⟨p.regular.add q.regular,fun x => ?_,?_⟩
  · rw [Pi.add_apply,p.initial,q.initial,add_zero]
  have e := p.equation.add q.equation
  rw [← smul_add] at e
  rw [weighted,smul_add,jet_add p.regular q.regular le_rfl,mul_add]
  unfold weighted at e
  convert e using 3
  abel

theorem Solves.vary (p : Solves l d L 1 f u) (c : Wiener.Field a b) :
    Solves l d L (1-c) (f-c*jet 4 u) u := by
  refine ⟨p.regular,p.initial,?_⟩
  have e := p.equation
  rw [one_mul] at e
  rw [sub_mul,one_mul,show f-c*jet 4 u-weighted L u-(jet 4 u-c*jet 4 u) =
    f-weighted L u-jet 4 u by abel]
  exact e

include x
theorem Solves.multiply (h : Multiplier l N j d c w K) :
    Solves l d L (1-c) (c*f+charge c w u) (c*u) := by
  refine ⟨h.regular.mul x.regular,fun t => ?_,?_⟩
  · rw [Pi.mul_apply,x.initial,mul_zero]
  have e := h.time.mul x.equation
  convert e using 1
  unfold weighted charge commutator
  funext z
  simp only [Pi.smul_apply,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,smul_eq_mul]
  ring

end

/-! ## One parametrix step leaves a pure power and a lower-order error -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {f g u v : Wiener.Field a b}

variable {c w z : Wiener.Field a b} {l : a ≤ b}
  {A B D : ℝ}


structure Stage (a b : ℝ) where
  value : Wiener.Field a b
  tail : Wiener.Field a b
  error : Wiener.Field a b

namespace Stage

variable {P Q : Stage a b} (h : Multiplier l N j d c w K) (bL : 1 ≤ L)

def start (f : Wiener.Field a b) : Stage a b := ⟨0,f,0⟩
def step (c w u : Wiener.Field a b) (P : Stage a b) : Stage a b :=
  ⟨u+c*P.value,P.tail,c*P.error+charge c w P.value⟩

def law (l : a ≤ b) (d L : ℝ) (c : Wiener.Field a b) (k : ℕ)
    (f : Wiener.Field a b) (P : Stage a b) :=
  Solves l d L (1-c) (f-c^k*P.tail+P.error) P.value

theorem law_start (l : a ≤ b) (d L : ℝ) (c f : Wiener.Field a b) :
    law l d L c 0 f (start f) := by
  simp only [law,start,pow_zero,one_mul,sub_self,add_zero]
  have z : jet 4 (0 : Wiener.Field a b) = 0 := by
    funext y
    change iteratedDeriv 4 (0 : ℝ → ℂ) y.2 = 0
    simp
  refine ⟨fun _ => contDiff_const,fun _ => rfl,?_⟩
  rw [z,weighted,smul_zero,sub_zero,mul_zero,sub_zero,smul_zero]
  exact fun t _ _ => hasDerivAt_const t (0:ℂ)

include h
theorem law_step (p : Solves l d L 1 f u) (q : law l d L c k (jet 4 u) P) :
    law l d L c (k+1) f (step c w u P) := by
  have e := (p.vary c).add (Solves.multiply q h)
  rw [show f-c*jet 4 u+(c*(jet 4 u-c^k*P.tail+P.error)+charge c w P.value) =
      f-c^(k+1)*P.tail+(c*P.error+charge c w P.value) by ring] at e
  exact e
end Stage

end

/-! ## Uniform price of a finite number of corrections -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {f g u v : Wiener.Field a b}

variable {c w z : Wiener.Field a b} {l : a ≤ b}
  {A B D : ℝ}


namespace Stage

variable {P Q : Stage a b} (h : Multiplier l N j d c w K) (bL : 1 ≤ L)


def budget (K : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => 1+(16*K+K+cost K)*budget K k

structure Good (N : ℤ) (j : ℕ) (L K : ℝ) (k : ℕ) (P : Stage a b) (M : ℝ) : Prop where
  tail : Cap N j P.tail M
  derivatives : Gains N j L P.value (budget K k*M)
  error : Cap N j P.error (budget K k*(L⁻¹*M))

theorem budget_nn (h : 0 ≤ K) (k : ℕ) : 0 ≤ budget K k := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    have a := cost_nn h
    rw [budget]
    positivity

theorem good_start (L K : ℝ) (p : Cap N j f M) : Good N j L K 0 (start f) M := by
  refine ⟨p,?_,?_⟩
  · intro i _
    have z : jet i (0 : Wiener.Field a b) = 0 := by
      funext y
      change iteratedDeriv i (0 : ℝ → ℂ) y.2 = 0
      simp
    simp only [start,z,budget,zero_mul,mul_zero]
    exact Wiener.Bound.zero _ _ _
  simp only [start,budget,zero_mul]
  exact Wiener.Bound.zero _ _ _

include h bL
theorem good_step (o : Classical 4 u) (r : Gains N j L u M)
    (v : Classical 4 P.value) (p : Good N j L K k P M) :
    Good N j L K (k+1) (step c w u P) M := by
  have a := h.bound.nn
  have b := r.nn
  have i := budget_nn a k
  have e := cost_nn a
  have hl := zero_lt_one.trans_le bL
  refine ⟨p.tail,?_,?_⟩
  · have m := r.add (h.multiply bL v p.derivatives) o (h.regular.mul v)
    apply m.enlarge hl
    rw [budget]
    nlinarith [mul_nonneg (add_nonneg a e) (mul_nonneg i b)]
  have y := h.space 0 (by decide)
  rw [zero_jet] at y
  apply ((y.mul p.error).add (h.charge_bound bL v p.derivatives)).enlarge
  rw [budget]
  have s : 0 ≤ L⁻¹*M := by positivity
  nlinarith [mul_nonneg (mul_nonneg a i) s]

end Stage

end

end Damped

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Damped.Solves.add
#print axioms MigrationGeometry.Carrier.Damped.Solves.vary
#print axioms MigrationGeometry.Carrier.Damped.Solves.multiply
#print axioms MigrationGeometry.Carrier.Damped.Stage.law_step
#print axioms MigrationGeometry.Carrier.Damped.Stage.good_start
#print axioms MigrationGeometry.Carrier.Damped.Stage.good_step
