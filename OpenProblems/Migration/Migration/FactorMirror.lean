import Migration.LabelFinal
import Migration.InitialMeanFast
import Migration.InitialMeanFourier

noncomputable section
open Set MeasureTheory
open scoped ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes ExactInitial.Packed
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

/-- Reverse the offsets in a Fourier table, conjugating its coefficients. -/
def mirror : ℕ → Table → Table
  | n, .entry r i => .join n (.entry 0 0) (.entry r (-i))
  | n, .join s l r => .join 0 (mirror n l) (mirror (n-s) r)

/-- The largest offset of any leaf from the initial frequency. -/
def maxShift : Table → ℕ
  | .entry _ _ => 0
  | .join s l r => max (maxShift l) (s+maxShift r)

/-- The real part of the coefficient of frequency zero, including repeated rows. -/
def dc : ℤ → Table → ℤ
  | k, .entry r _ => if k = 0 then r else 0
  | k, .join s l r => dc k l + dc (k+s) r

private theorem entry_signal (k r i : ℤ) (x : ℝ) :
    (Table.entry r i).signal k x = ((r:ℂ)+(i:ℂ)*Complex.I)*carrier k x :=
  Table.wave_entry _ k r i x

private theorem join_signal (k : ℤ) (s : ℕ) (l r : Table) (x : ℝ) :
    (Table.join s l r).signal k x = l.signal k x + r.signal (k+s) x :=
  Table.wave_join _ k s l r x

private theorem carrier_star (k : ℤ) (x : ℝ) :
    carrier (-k) x = conj (carrier k x) := by
  unfold carrier
  rw [← Complex.exp_conj,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_I,
    map_intCast,Int.cast_neg]
  congr 1
  ring

private theorem reflected_signal (t : Table) (n : ℕ) (a b : ℤ)
    (ok : maxShift t ≤ n) (e : a + b + n = 0) (x : ℝ) :
    (mirror n t).signal a x = star (t.signal b x) := by
  induction t generalizing n a b with
  | entry r i =>
    have aux : a + (n:ℤ) = -b := by omega
    rw [mirror,join_signal,entry_signal,entry_signal,entry_signal,aux,carrier_star]
    simp only [Complex.star_def,map_mul,map_add,map_intCast,Complex.conj_I,
      Int.cast_neg,Int.cast_zero]
    ring
  | join s l r il ir =>
    rw [maxShift,max_le_iff] at ok
    rw [mirror,join_signal,join_signal,Nat.cast_zero,add_zero,star_add,
      il n a b ok.1 e,ir (n-s) a (b+s) (by omega) (by omega)]

theorem mirror_signal (m : ℕ) (t : Table) (ok : maxShift t ≤ 2*m) (x : ℝ) :
    (mirror (2*m) t).signal (-(m:ℤ)) x = star (t.signal (-(m:ℤ)) x) :=
  reflected_signal t (2*m) _ _ ok (by omega) x

theorem table_periodic (k : ℤ) (t : Table) : Function.Periodic (t.signal k) period := by
  intro x
  induction t generalizing k with
  | entry r i => rw [entry_signal,entry_signal,carrier_periodic k x]
  | join s l r il ir => rw [join_signal,join_signal,il k,ir (k+s)]

private theorem mode_integral_zero (k : ℤ) (hk : k ≠ 0) (b : ℂ) :
    (∫ x in (0:ℝ)..period, (b * carrier k x).re) = 0 := by
  let c := b / ((k:ℂ) * Complex.I)
  have hn : (k:ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
  have hd (x : ℝ) : HasDerivAt (fun y => (c * carrier k y).re) (b * carrier k x).re x := by
    apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((carrier_deriv k x).const_mul c)).congr_deriv
    rw [Complex.reCLM_apply,← mul_assoc,show c * ((k:ℂ)*Complex.I) = b from div_mul_cancel₀ _ hn]
  have cc : Continuous (carrier k) :=
    continuous_iff_continuousAt.mpr fun x => (carrier_deriv k x).continuousAt
  have ci : Continuous (fun x => (b * carrier k x).re) :=
    Complex.continuous_re.comp (continuous_const.mul cc)
  have he : carrier k period = carrier k 0 := by simpa using carrier_periodic k 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (ci.intervalIntegrable ..),
    he,sub_self]

theorem table_integral (k : ℤ) (t : Table) :
    (∫ x in (0:ℝ)..period, (t.signal k x).re) = period * (dc k t:ℝ) := by
  have hi (j : ℤ) (u : Table) :
      IntervalIntegrable (fun x => (u.signal j x).re) volume 0 period :=
    (Complex.continuous_re.comp (continuous_iff_continuousAt.mpr
      fun x => (Table.signal_deriv j u x).continuousAt)).intervalIntegrable ..
  induction t generalizing k with
  | entry r i =>
    by_cases hk : k = 0
    · subst k
      simp [entry_signal,dc,smul_eq_mul]
    · simp only [entry_signal,mode_integral_zero k hk,dc,if_neg hk,Int.cast_zero,mul_zero]
  | join s l r il ir =>
    simp only [join_signal,Complex.add_re,dc,Int.cast_add]
    rw [intervalIntegral.integral_add (hi k l) (hi (k+s) r),il k,ir (k+s),mul_add]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.mirror_signal
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.table_periodic
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.table_integral
