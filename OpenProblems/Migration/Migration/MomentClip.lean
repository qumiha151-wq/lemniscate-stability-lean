import Migration.MomentEntryCost

/-! The integer rounding performed on the original static row agrees
with the componentwise nearest-grid operation on the Laurent series. -/

noncomputable section
open scoped ComplexConjugate
namespace MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
open MigrationGeometry.RestartDuhamel Laurent
set_option maxHeartbeats 1000000

private theorem floor_formula (x : ℤ) :
    ⌊4096*((x:ℝ)/2^57)+1/2⌋ = (x+2^44)/2^45 := by
  have e : 4096*((x:ℝ)/2^57)+1/2 =
      ((x+2^44:ℤ):ℝ)/((2^45:ℕ):ℝ) := by push_cast; ring
  rw [e,Int.floor_div_natCast,Int.floor_intCast]
  norm_num

theorem rounded_coordinate (x : ℤ) :
    roundCoord ((x:ℝ)/2^57) = (nearest x:ℝ)/4096 := by
  unfold roundCoord nearest
  have e : (x:ℝ)/2^57 < 0 ↔ x<0 := by
    rw [div_lt_iff₀ (by positivity),zero_mul,Int.cast_lt_zero]
  simp only [e]
  split
  · rw [←neg_div,←Int.cast_neg (R:=ℝ) x,floor_formula,Int.cast_neg]
  · rw [floor_formula]

theorem round_neg (x : ℝ) : roundCoord (-x) = -roundCoord x := by
  rcases lt_trichotomy x 0 with e|e|e
  · rw [roundCoord,if_neg (by linarith : ¬ -x<0),roundCoord,if_pos e]
    ring
  · subst x
    norm_num [roundCoord]
  · rw [roundCoord,if_pos (by linarith : -x<0),roundCoord,if_neg e.not_gt,neg_neg]
    ring

def quant (z : ℂ) : ℂ := ⟨roundCoord z.re,roundCoord z.im⟩

private theorem quant_zero : quant 0=0 := by
  apply Complex.ext <;> norm_num [quant,roundCoord]

private theorem quant_conj (z : ℂ) : quant (conj z) = conj (quant z) := by
  apply Complex.ext <;> simp [quant,round_neg]

theorem chosen (a : Raw) (e : active a) : quant (jet 1 a) = short a := by
  rw [jet_slope,short,pr,pi,if_pos e,if_pos e]
  have re (x y : ℤ) (d : ℝ) :
      (gauss x y / (d:ℂ)).re = (x:ℝ)/d := by
    rw [div_eq_mul_inv,←Complex.ofReal_inv]
    simp only [gauss,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
      Complex.I_re,Complex.I_im]
    ring
  have im (x y : ℤ) (d : ℝ) :
      (gauss x y / (d:ℂ)).im = (y:ℝ)/d := by
    rw [div_eq_mul_inv,←Complex.ofReal_inv]
    simp only [gauss,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
      Complex.I_re,Complex.I_im]
    ring
  rw [show (2:ℂ)^57=((2^57:ℝ):ℂ) by push_cast; rfl,
    show (4096:ℂ)=((4096:ℝ):ℂ) by norm_num]
  apply Complex.ext
  · simp only [quant,re,rounded_coordinate]
  · simp only [quant,im,rounded_coordinate]

theorem clip_pair {n : ℕ} (ne : n≠0) (z : ℂ) :
    clipped (pair 0 n z) =
      if n≤500 then pair 0 n (quant z) else 0 := by
  rw [clipped,pair,Finsupp.sum_add_index_of_disjoint (pair_disjoint 0 ne z)]
  have hz : (⟨roundCoord (0:ℂ).re,roundCoord (0:ℂ).im⟩:ℂ)=0 := quant_zero
  rw [Finsupp.sum_single_index (by simp only [hz]; split <;> simp),
    Finsupp.sum_single_index (by simp only [hz]; split <;> simp)]
  have e : |(n:ℤ)| ≤ 500 ↔ n≤500 := by rw [abs_of_nonneg (by omega)]; omega
  change (if (0:ℤ)=0 ∧ |(n:ℤ)|≤500 then Finsupp.single ((0:ℤ),(n:ℤ)) (quant z) else 0) +
    (if (0:ℤ)=0 ∧ |-(n:ℤ)|≤500 then Finsupp.single ((0:ℤ),-(n:ℤ)) (quant (conj z)) else 0) = _
  simp only [quant_conj,abs_neg,e]
  by_cases h : n≤500 <;> simp [h,pair]

theorem clip_cell (a : Raw) (ht : a.time=0) :
    clipped (cell a (jet 1 a)) = cell a (short a) := by
  by_cases n : a.space=0
  · rw [jet_zero (by decide : 1≠0) a n,short_zero a n,cell_zero]
    simp [clipped]
  unfold cell
  rw [if_pos ht,if_pos ht,clip_pair n]
  split
  · rename_i b
    rw [chosen _ (by simp [active,ht,b])]
  · rename_i b
    have z : short a = 0 := by simp [short,pr,pi,active,ht,b,gauss]
    rw [z,pair_zero]

theorem clip_row (l : List Raw) (ht : ∀ a∈l, a.time=0)
    (ord : List.Pairwise (fun a b : Raw => a.space<b.space) l) :
    clipped (row (jet 1) l) = row short l := by
  induction l with
  | nil => simp [row,clipped]
  | cons a l ih =>
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp ht
    obtain ⟨step,tail⟩ := List.pairwise_cons.mp ord
    rw [row_cons,row_cons,←clip_cell a ha,←ih hb tail]
    exact Finsupp.sum_add_index_of_disjoint (row_disjoint step _ _) _

end MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments.clip_row
