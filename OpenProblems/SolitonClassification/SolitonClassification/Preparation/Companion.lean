import SolitonClassification.Preparation.Division

/-! # The companion operator and its cyclic vector -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {n : ℕ}

abbrev Space (n : ℕ) := Fin n → ℝ
def basis (i : Fin n) : Space n := Pi.single i 1
def read (n : ℕ) (t : ℝ) : Space n →L[ℝ] ℝ :=
  ∑ i : Fin n,t^i.val • (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ)

theorem read_apply (t : ℝ) (x : Space n) : read n t x=∑ i,t^i.val*x i := by
  rw [read,sum_apply];rfl

theorem on_basis (t : ℝ) (i : Fin n) : read n t (basis i)=t^i.val := by
  simp [read_apply,basis,Pi.single_apply]

theorem read_smooth (n : ℕ) : ContDiff ℝ ω (read n) := by
  unfold read;fun_prop

def companion (x : Space (n+1)) : Op (Space (n+1)) :=
  (∑ i : Fin n,(ContinuousLinearMap.proj i.castSucc).smulRight (basis i.succ))+
    (ContinuousLinearMap.proj (Fin.last n)).smulRight x

theorem companion_apply (x y : Space (n+1)) :
    companion x y=(∑ i : Fin n,y i.castSucc • basis i.succ)+y (Fin.last n) • x := by
  rw [companion,add_apply,sum_apply];rfl

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {n : ℕ}

theorem shift_basis (x : Space (n+1)) (i : Fin n) :
    companion x (basis i.castSucc)=basis i.succ := by
  rw [companion_apply]
  have j : basis i.castSucc (Fin.last n)=0 :=
    Pi.single_eq_of_ne (Ne.symm i.castSucc_ne_last) _
  simp only [j,zero_smul,add_zero]
  rw [Finset.sum_eq_single i]
  · simp [basis]
  · intro b _ h
    have u : b.castSucc≠i.castSucc := fun v => h (Fin.castSucc_injective _ v)
    simp [basis,Pi.single_eq_of_ne u]
  · simp

theorem last_basis (x : Space (n+1)) :
    companion x (basis (Fin.last n))=x := by
  rw [companion_apply]
  simp [basis,Fin.castSucc_ne_last]

theorem companion_smooth (n : ℕ) :
    ContDiff ℝ ω (companion (n:=n)) := by
  unfold companion;fun_prop

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {n : ℕ}

theorem intermediate (x : Space (n+1)) (i : Fin (n+1)) :
    (companion x ^ i.val) (basis 0)=basis i := by
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [Fin.val_succ,pow_succ',mul_apply_eq_comp]
    rw [Fin.val_castSucc] at ih
    rw [ih,shift_basis]

theorem full_cycle (x : Space (n+1)) :
    (companion x ^ (n+1)) (basis 0)=x := by
  have j := intermediate x (Fin.last n)
  rw [Fin.val_last] at j
  rw [pow_succ',mul_apply_eq_comp,j,last_basis]

theorem scaled_cycle (r : ℝ) (x : Space (n+1)) :
    ((r • companion x) ^ (n+1)) (basis 0)=r^(n+1) • x := by
  rw [smul_pow,smul_apply,full_cycle]

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {n : ℕ}

def remainder (x : Space n) (t : ℝ) := t^n-read n t x

theorem read_companion (t : ℝ) (x y : Space (n+1)) (h : remainder x t=0) :
    read (n+1) t (companion x y)=t * read (n+1) t y := by
  have h1 : read (n+1) t x=t^(n+1) := (sub_eq_zero.mp h).symm
  rw [companion_apply,map_add,map_sum,map_smul,h1]
  simp only [map_smul,on_basis,Fin.val_succ,smul_eq_mul]
  rw [read_apply,Fin.sum_univ_castSucc,mul_add,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl;intro i _;rw [Fin.val_castSucc,pow_succ];ring
  · rw [Fin.val_last,pow_succ];ring

theorem adjust (x : Space (n+1)) (t : ℝ) :
    remainder (x+remainder x t • basis 0) t=0 := by
  simp [remainder,map_add,on_basis]

theorem scaled_read (x y : Space (n+1)) (r t : ℝ) :
    read _ t ((r • companion (x+remainder x t • basis 0)) y)=r*t * read _ t y := by
  rw [smul_apply,map_smul,read_companion _ _ _ (adjust x t),smul_eq_mul,mul_assoc]

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.on_basis
#print axioms ClosedSimilarity.Preparation.read_smooth
#print axioms ClosedSimilarity.Preparation.companion_apply
#print axioms ClosedSimilarity.Preparation.shift_basis
#print axioms ClosedSimilarity.Preparation.last_basis
#print axioms ClosedSimilarity.Preparation.companion_smooth
#print axioms ClosedSimilarity.Preparation.full_cycle
#print axioms ClosedSimilarity.Preparation.scaled_cycle
#print axioms ClosedSimilarity.Preparation.read_companion
#print axioms ClosedSimilarity.Preparation.adjust
#print axioms ClosedSimilarity.Preparation.scaled_read
