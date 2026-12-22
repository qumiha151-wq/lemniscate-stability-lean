import Migration.Carrier.Wiener.CompleteData

/-! # One fixed point for the background and total equation over real physical data -/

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

variable {ρ : ℝ}

variable {P Q : Pair a b} {F : Pair a b → Pair a b}

def Shrinks (N : ℤ) (j : ℕ) (F : Pair a b → Pair a b) (A : ℝ) :=
  ∀ {P Q d}, Strong N j P A → Strong N j Q A → Strong N j (P-Q) d →
    Strong N j (F P - F Q) (d/2)

theorem fixed_point (n : 0 < N) (u : 0 ≤ A)
    (m : ∀ {P}, Strong N j P A → Strong N j (F P) A) (s : Shrinks N j F A) :
    ∃ P, Strong N j P A ∧ F P = P := by
  let K := {x : Triple a b | Triple.Valid N j x} ∩ Metric.closedBall 0 A
  have c : IsClosed K := (Triple.closed _ _).inter Metric.isClosed_closedBall
  have : CompleteSpace K := c.isComplete.completeSpace_coe
  have z : (0 : Triple a b) ∈ K :=
    ⟨Triple.valid_zero _ _,Metric.mem_closedBall.mpr (by simpa using u)⟩
  have : Nonempty K := ⟨⟨0,z⟩⟩
  let V (x : K) := Triple.pair N j x.val
  have h (x : K) : Strong N j (V x) A :=
    Triple.Valid.strong x.property.1 n (by simpa using Metric.mem_closedBall.mp x.property.2)
  have g (x : K) : ∃ y : K, V y = F (V x) := by
    obtain ⟨y,l,b,t⟩ := Triple.onto n (m (h x))
    exact ⟨⟨y,l,Metric.mem_closedBall.mpr (by simpa using t)⟩,b⟩
  choose G v using g
  have w (x y : K) : dist (G x) (G y) ≤ dist x y / 2 := by
    have b := (Triple.Valid.sub x.property.1 y.property.1).strong n
      (le_refl ‖x.val - y.val‖)
    rw [Triple.pair_sub n] at b
    have r : Strong N j (V (G x) - V (G y)) (‖x.val - y.val‖ / 2) := by
      rw [v,v]
      exact s (h x) (h y) b
    change dist (G x).val (G y).val ≤ dist x.val y.val / 2
    rw [dist_eq_norm,dist_eq_norm]
    apply (Triple.Valid.sub (G x).property.1 (G y).property.1).bound n
    rw [Triple.pair_sub n]
    exact r
  have k : ContractingWith (1/2) G := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    push_cast
    linarith [w x y]
  let x := ContractingWith.fixedPoint G k
  have e : G x = x := k.fixedPoint_isFixedPt
  exact ⟨V x,h x,(v x).symm.trans (congrArg V e)⟩

end

/-! ## A one-step criterion for solving the exact real equation with complex Fourier data -/

section

open Frequency Evolution LongPeriod CellFourier
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {A B C D : ℝ}

variable {f g : Field a b}

variable {ρ : ℝ}

variable {P Q : Pair a b} {F : Pair a b → Pair a b}

theorem Shrinks.solve (n : 0 < N) (s : Shrinks N j F A) (u : Strong N j (F 0) (A/2)) :
    ∃ P, Strong N j P A ∧ F P = P := by
  have k : 0 ≤ A := by linarith [u.nn]
  refine fixed_point n k ?_ s
  intro P h
  have z := (Coupled.zero (a:=a) (b:=b) N j (N:ℝ)⁻¹).grow n k
  have e := (s h z (d:=A) (by simpa only [sub_zero])).add u
  rwa [sub_add_cancel,add_halves] at e

def re (P : Pair a b) : Pair a b := fun i x => (P i x).re
def im (P : Pair a b) : Pair a b := fun i x => (P i x).im

theorem re_sub (P Q : Pair a b) : re (P-Q) = re P - re Q := by
  ext i x
  simp [re]

theorem real_equation (n : 0 < N) (f : ∀ P, re (F P) = F P)
    (k : Strong N j (F 0) (A/2))
    (d : ∀ {P Q r}, Strong N j P A → Strong N j Q A → Strong N j (P-Q) r →
      Strong N j (F P - F Q - re (P-Q)) (r/2)) :
    ∃ P, Strong N j P A ∧ re P = P ∧ F P = 0 := by
  let G := fun P => re P - F P
  have s : Shrinks N j G A := by
    intro P Q r p q h
    have z := (d p q h).neg
    rw [show G P - G Q = -(F P - F Q - re (P-Q)) by
      simp only [G,re_sub]; abel]
    exact z
  have u : Strong N j (G 0) (A/2) := by
    have a : re (0 : Pair a b) = 0 := by ext i x; simp [re]
    rw [show G 0 = -F 0 by simp only [G,a,zero_sub]]
    exact k.neg
  obtain ⟨P,h,b⟩ := s.solve n u
  have e : re (re P) = re P := by ext i x; simp [re]
  have t := congrArg re b
  change re (re P - F P) = re P at t
  rw [re_sub,f,e] at t
  have w : F P = 0 := by exact sub_eq_self.mp t
  change re P - F P = P at b
  rw [w,sub_zero] at b
  exact ⟨P,h,b,w⟩

end

end Wiener

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Wiener.fixed_point
#print axioms MigrationGeometry.Carrier.Wiener.Shrinks.solve
#print axioms MigrationGeometry.Carrier.Wiener.real_equation
