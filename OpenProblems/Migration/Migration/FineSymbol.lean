import Migration.FineTree

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine
open PhysicalModes GeometricRate Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def term (k : ℕ) (c s : ℤ) : Pair :=
  pairAdd (pairShift (53+k) (.scalar s,.scalar c))
    (pairShift (53-k) (.scalar (-s),.scalar c))

def encode : List Mode → Pair
  | [] => pairScalar 0
  | (k,c,s)::l => pairAdd (term k c s) (encode l)

def numer : ℤ := -1169252650800195694168961433579985947095601193744026015062509163564742
def alpha : ℝ := numer/2^255
def adjust : Pair := pairAdd (pairShift 2 (pairScalar (-numer))) (pairScalar numer)

theorem alpha_small : |alpha| ≤ 1/2^25 := by norm_num [alpha,numer]

theorem eval_term (k : ℕ) (band : k ≤ 53) (c s : ℤ) (x : ℝ) :
    evalAt (-53) (term k c s) x =
    2*Complex.I*((((c:ℝ)*Real.cos (k*x)+(s:ℝ)*Real.sin (k*x)):ℝ):ℂ) := by
  rw [term,eval_add,eval_shift (show (-53:ℤ)+((53+k:ℕ):ℤ)=(k:ℤ) by omega),
    eval_shift (show (-53:ℤ)+((53-k:ℕ):ℤ)= -(k:ℤ) by omega)]
  simp only [evalAt,pairValue,value_scalar,carrier_trig,Int.cast_neg,Int.cast_natCast,neg_mul,
    Real.cos_neg,Real.sin_neg]
  push_cast
  ring

theorem eval_encode (l : List Mode) (band : ∀ m ∈ l, m.1 ≤ 53) (x : ℝ) :
    evalAt (-53) (encode l) x = 2*Complex.I*(series l x:ℂ) := by
  induction l with
  | nil => simp [encode,evalAt,series]
  | cons m l ih =>
    obtain ⟨k,c,s⟩ := m
    rw [encode,eval_add,eval_term _ (band _ List.mem_cons_self),
      ih (fun m hm => band m (List.mem_cons_of_mem _ hm))]
    simp only [series,List.map_cons,List.sum_cons,Complex.ofReal_add,mul_add]

theorem eval_wave (x : ℝ) :
    evalAt (-53) (encode data) x = (2:ℂ)^21*((wave x:ℂ)*Complex.I) := by
  rw [eval_encode data (by decide +kernel),wave]
  push_cast
  ring

theorem eval_adjust (x : ℝ) :
    evalAt (-1) adjust x = (2:ℂ)^256*(((-(alpha*Real.sin x):ℝ):ℂ)*Complex.I) := by
  rw [adjust,eval_add,eval_shift (show (-1:ℤ)+(2:ℕ)=1 by decide)]
  simp only [evalAt,value_pairScalar,carrier_trig,Int.cast_neg,Int.cast_one,neg_mul,one_mul,
    Real.cos_neg,Real.sin_neg,alpha]
  push_cast
  ring

def size (l : List Mode) := (l.map fun m => m.2.1.natAbs + m.2.2.natAbs).sum

theorem series_abs (l : List Mode) (x : ℝ) : |series l x| ≤ (size l:ℝ) := by
  induction l with
  | nil => simp [size,series]
  | cons m l ih =>
    obtain ⟨k,c,s⟩ := m
    change |(c:ℝ)*Real.cos (k*x)+(s:ℝ)*Real.sin (k*x) + series l x| ≤
      ((c.natAbs+s.natAbs+size l:ℕ):ℝ)
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs]
    apply (abs_add_le ..).trans
    refine add_le_add ((abs_add_le ..).trans ?_) ih
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))

theorem wave_abs (x : ℝ) : |wave x| ≤ 12 := by
  rw [wave,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2^20),div_le_iff₀ (by norm_num)]
  exact (series_abs data x).trans (by exact_mod_cast (show size data ≤ 12*2^20 by decide +kernel))

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.eval_wave
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.eval_adjust
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.wave_abs
