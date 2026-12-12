import Migration.EnergyColumns

/-! Identifying a compressed integer spatial row with its Laurent evaluation. -/

noncomputable section
open scoped ComplexConjugate
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit KernelMoments
set_option maxHeartbeats 1100000

theorem complex_plus (x y : Code) : complex (plus x y)=complex x+complex y := by
  simp [complex,plus,gauss]
  ring

theorem complex_move (n : ℕ) (z : Code) :
    complex (move n z)=complex z*↑(((2:ℝ)^320)^n) := by
  simp only [move,complex,gauss,Int.shiftLeft_eq,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    Complex.ofReal_pow,Complex.ofReal_ofNat,←pow_mul]
  ring

theorem complex_star (z : Code) : complex (starCode z) = conj (complex z) := by
  simp [complex,gauss,starCode]

theorem pair_column (f : Mode) (a : Raw) (ha : a.space≤5400) (t j : ℤ) :
    pack (pair t a.space (complex (f a))) j 5400 320 =
    if t=j then complex (col f a) else 0 := by
  have ep : exponent 5400 (t,(a.space:ℤ)) = 5400+a.space := by simp [exponent]; omega
  have en : exponent 5400 (t,-(a.space:ℤ)) = 5400-a.space := by simp [exponent]; omega
  rw [pair,pack_add,pack_single,pack_single,col,complex_plus,complex_move,complex_move,complex_star]
  by_cases e : t=j
  · simp only [weight,ep,en,if_pos e]
  · simp [weight,e]

theorem cell_column (f : Mode) (a : Raw) (ha : a.space≤5400) (j : ℤ) :
    pack (cell a (signed f a)) j 5400 320 =
    if j.natAbs=a.time then complex (col f a) else 0 := by
  rw [cell_eq]
  split
  · rename_i h
    rw [pair_column _ _ ha]
    by_cases e : (0:ℤ)=j
    · rw [if_pos e,if_pos (by omega)]
    · rw [if_neg e,if_neg (by omega)]
  · rw [pack_add,pair_column _ _ ha,pair_column _ _ ha]
    by_cases e : (a.time:ℤ)=j
    · rw [if_pos e,if_neg (by omega),if_pos (by omega),add_zero]
    rw [if_neg e,zero_add]
    by_cases b : -(a.time:ℤ)=j
    · rw [if_pos b,if_pos (by omega)]
    · rw [if_neg b,if_neg (by omega)]

theorem raw_column (f : Mode) (l : List Raw) (k : ℕ)
    (h : ∀a∈l,a.time=k ∧ a.space≤5400) (j : ℤ) :
    pack (series f l) j 5400 320 = if j.natAbs=k then complex (written f l) else 0 := by
  induction l with
  | nil => simp [series,row,pack,written,complex,gauss]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp h
    unfold series at *
    rw [row_cons,pack_add,cell_column f a ha.2,ha.1,ih hl,written,complex_plus]
    split <;> simp

theorem testColumn.pack_eq {k : ℕ} {f : Mode} {ll : List (List Raw)} {z : Code}
    (h : testColumn k f ll z) (j : ℤ) :
    pack (series f ll.flatten) j 5400 320 =
      if j.natAbs=k then complex z else 0 := by
  rw [←h.2,combine_eq]
  apply raw_column
  intro a ha
  obtain ⟨l,hl,ha⟩ := List.mem_flatten.mp ha
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h.1 l hl) a ha)

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.testColumn.pack_eq
