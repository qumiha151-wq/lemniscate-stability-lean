import Migration.MomentEntryCost
import Migration.MomentSquareData

/-! The packed integer identity evaluates to a true equality of Laurent
arrays, via spatial Fourier inversion on the static row. -/

noncomputable section
open scoped ComplexConjugate
namespace MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
open MigrationGeometry.RestartDuhamel Laurent ExactInitial.Packed
set_option maxHeartbeats 1400000

def laneValue (f : Lane) (D : ℝ) (a : Raw) : ℂ := gauss (f a).1 (f a).2 / (D:ℂ)
def squareAmp (a : Raw) := laneValue squareLane (2*4096^2) a
def squareRows : Series := row squareAmp staticSquare

private theorem same_wave (n : ℤ) (x : ℝ) : Field.wave n x=carrier n x := by
  unfold Field.wave carrier
  push_cast
  rw [mul_assoc]

private theorem one_symbol (N : ℕ) (f : Lane) (a : Raw) (ha : a.space≤N)
    (ht : a.time=0) (D : ℝ) (hd : D≠0) (x : ℝ) :
    carrier (-(N:ℤ)) x * pairValue (signedEntry N a (f a)) x =
      (D:ℂ)*value (cell a (laneValue f D a)) 0 x := by
  have e₁ : carrier (-(N:ℤ)) x * carrier ((N+a.space:ℕ):ℤ) x = carrier a.space x := by
    rw [←carrier_add]; congr 1; omega
  have e₂ : carrier (-(N:ℤ)) x * carrier ((N-a.space:ℕ):ℤ) x = carrier (-(a.space:ℤ)) x := by
    rw [←carrier_add]; congr 1; omega
  simp only [signedEntry,value_pairAdd,value_pairShift,mul_add,←mul_assoc,e₁,e₂]
  simp only [cell,if_pos ht,pair,Laurent.value_add,value_single,same_wave,carrier_zero,
    laneValue,gauss,pairValue,value_scalar,map_div₀,map_add,map_mul,map_intCast,Complex.conj_I,
    Complex.conj_ofReal,Int.cast_neg]
  have d : (D:ℂ)≠0 := by exact_mod_cast hd
  field_simp

private theorem word_value (N : ℕ) (f : Lane) (l : List Raw)
    (D : ℝ) (hd : D≠0) (ht : ∀ a∈l, a.time=0)
    (off : ∀a∈l, ¬a.space≤N → laneValue f D a=0) (x : ℝ) :
    carrier (-(N:ℤ)) x*pairValue (polynomial N f l) x =
      (D:ℂ)*value (row (laneValue f D) l) 0 x := by
  induction l with
  | nil => simp [polynomial,row]
  | cons a l ih =>
    obtain ⟨t,u⟩ := List.forall_mem_cons.mp ht
    obtain ⟨b,c⟩ := List.forall_mem_cons.mp off
    rw [polynomial,row_cons,Laurent.value_add,mul_add (D:ℂ)]
    split
    · rename_i e
      rw [value_pairAdd,mul_add,one_symbol N f a e t D hd,ih u c]
    · rename_i e
      rw [b e,cell_zero,value_zero,mul_zero,zero_add,ih u c]

private theorem word_relation {p q : List Raw} (ok : packedZero p q) (x : ℝ) :
    2*pairValue (polynomial 500 firstLane p) x ^ 2 =
      pairValue (polynomial 1000 squareLane q) x := by
  obtain ⟨a,b⟩ := packed_eq ok
  have h : pairValue (difference p q) x = 0 := by simp [pairValue,Expr.value,a,b]
  rw [difference,value_pairAdd,value_pairScale,value_pairMul,value_pairNeg] at h
  push_cast at h
  linear_combination h

theorem product_word {p q : List Raw} (ok : packedZero p q) (ht : ∀ a∈p, a.time=0)
    (band : ∀ a∈q, a.space<1001) (hq : ∀a∈q, a.time=0) (x : ℝ) :
    value (convolve (row short p) (row short p)) 0 x = value (row squareAmp q) 0 x := by
  have short_value : laneValue firstLane 4096 = short := by
    funext a
    simp [laneValue,firstLane,short]
  have P := word_value 500 firstLane p 4096 (by norm_num) ht (by
    intro a _ ha
    rw [short_value]
    simp [short,pr,pi,active,ha,gauss]) x
  rw [short_value] at P
  have Q := word_value 1000 squareLane q (2*4096^2) (by norm_num) hq (by
    intro a ha e
    have := band a ha
    omega) x
  change _ = ((2*4096^2:ℝ):ℂ)*value (row squareAmp q) 0 x at Q
  have S : carrier (-(1000:ℤ)) x = carrier (-(500:ℤ)) x ^ 2 := by
    rw [sq,←carrier_add]
    norm_num
  rw [value_convolve]
  norm_num at P Q
  rw [←word_relation ok, S] at Q
  have e : 2*(carrier (-500) x*pairValue (polynomial 500 firstLane p) x)^2 =
      33554432 * value (row squareAmp q) 0 x := by linear_combination Q
  rw [P] at e
  linear_combination (1/33554432:ℂ) * e

theorem static_eq {p q : Series} (hp : Static p) (hq : Static q)
    (same : ∀ x, value p 0 x=value q 0 x) : p=q := by
  have cc (r : Series) (hr : Static r) (n : ℤ) :
      PhysicalModes.coeff (value r 0) n = r (0,n) := by
    rw [coeff_value]
    unfold Finsupp.sum
    rw [Finset.sum_eq_single (0,n)]
    · simp [Field.wave]
    · intro k hk ne
      exact if_neg (fun e => ne (Prod.ext (hr _ hk) e.symm))
    · intro e
      simp [Finsupp.notMem_support_iff.mp e]
  apply Finsupp.ext
  intro k
  by_cases e : k.1=0
  · have ek : k=(0,k.2) := Prod.ext e rfl
    calc
      _ = p (0,k.2) := congrArg p ek
      _ = q (0,k.2) := by rw [←cc p hp,←cc q hq,funext same]
      _ = _ := congrArg q ek.symm
  · have pz := Finsupp.notMem_support_iff.mp (show k∉p.support from fun h => e (hp k h))
    have qz := Finsupp.notMem_support_iff.mp (show k∉q.support from fun h => e (hq k h))
    exact pz.trans qz.symm

end MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments.product_word
