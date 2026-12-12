import Migration.RateBudget
import Migration.EnergyColumnArithmetic

/-! Accumulation of the clock derivative from separately tested
spatial rows. Each input row contributes to several time harmonics. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit KernelMoments
set_option maxHeartbeats 1200000

theorem clockCode_even (k : ℕ) (j : ℤ) : clockCode k (-j) = clockCode k j := by
  induction k using Nat.twoStepInduction generalizing j with
  | zero => rfl
  | one => simp [clockCode]
  | more k a b =>
    have p : ((k+1:ℕ):ℤ)= -j ↔ -((k+1:ℕ):ℤ)=j := by omega
    have q : -((k+1:ℕ):ℤ)= -j ↔ ((k+1:ℕ):ℤ)=j := by omega
    rw [clockCode,clockCode,show -j-1= -(j-(-1)) by omega,
      show -j-(-1)= -(j-1) by omega,b,b,a]
    simp only [p,q]
    ring

theorem homogeneous_rate (k : ℕ) (l : List Raw)
    (h : ∀a∈l,a.time=k ∧ a.space≤5400) (j : ℤ) :
    pack (weightedRate l) j 5400 320 = clockCode k j * complex (written angleMode l) := by
  induction l with
  | nil => simp [weightedRate,pack,written,complex,gauss]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp h
    change pack (rateTermArray a+weightedRate l) _ _ _ = _
    rw [pack_add,rate_term_pack a ha.2,ha.1,ih hl,written,complex_plus,mul_add]

def BasisAt (k : ℕ) (l : List Raw) (z : Code) : Prop :=
  ∀j : ℤ, pack (weightedRate l) j 5400 320 = clockCode k j * complex z

theorem testColumn.rate_eq {k : ℕ} {ll : List (List Raw)} {z : Code}
    (h : testColumn k angleMode ll z) : BasisAt k ll.flatten z := by
  rw [←h.2,combine_eq]
  intro j
  apply homogeneous_rate
  intro a ha
  obtain ⟨l,hl,ha⟩ := List.mem_flatten.mp ha
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h.1 l hl) a ha)

inductive BasisColumns (g : ℕ→Code) : ℕ → List (List Raw) → Prop
  | nil (s : ℕ) : BasisColumns g s []
  | cons {s : ℕ} {l : List Raw} {ls : List (List Raw)}
      (head : BasisAt s l (g s)) (tail : BasisColumns g (s+1) ls) :
      BasisColumns g s (l::ls)

def weightedCodes (g : ℕ→Code) (j : ℤ) : ℕ → ℕ → Code
  | 0,_ => (0,0)
  | n+1,s => plus (mul (clockCode s j) (g s)) (weightedCodes g j n (s+1))

theorem weighted_even (g : ℕ→Code) (j : ℤ) (n s : ℕ) :
    weightedCodes g (-j) n s = weightedCodes g j n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [weightedCodes,weightedCodes,clockCode_even,ih]

theorem BasisColumns.join {g : ℕ→Code} {s : ℕ} {ls : List (List Raw)}
    (h : BasisColumns g s ls) (j : ℤ) :
    pack (weightedRate ls.flatten) j 5400 320 = complex (weightedCodes g j ls.length s) := by
  induction h with
  | nil s => simp [weightedRate,pack,weightedCodes,complex,gauss]
  | @cons s l ls head _ ih =>
    have ap : weightedRate (l++ls.flatten)=weightedRate l+weightedRate ls.flatten := by
      simp only [weightedRate,List.map_append,List.sum_append]
    rw [List.flatten_cons,ap,pack_add,head j,ih,List.length_cons,weightedCodes,
      complex_plus,complex_mul]

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.BasisColumns.join
