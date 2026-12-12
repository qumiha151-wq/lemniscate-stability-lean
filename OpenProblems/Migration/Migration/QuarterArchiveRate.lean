import Migration.QuarterArchiveTrace

/-! A continuous native-time derivative throughout the archive, including the
one-sided endpoints where the arccosine phase itself has no finite derivative. -/

noncomputable section
open Set Filter
open scoped Topology
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel PhysicalModes
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000

def clockPolynomial : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => fun t => 2*t/firstWidth-1
  | n+2 => fun t => 2*(2*t/firstWidth-1)*clockPolynomial (n+1) t - clockPolynomial n t

theorem clockPolynomial_smooth (n : ℕ) : ContDiff ℝ 1 (clockPolynomial n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact contDiff_const
  | one => simp only [clockPolynomial]; fun_prop
  | more n hn hs =>
    have c : ContDiff ℝ 1 (fun t : ℝ => 2*(2*t/firstWidth-1)) := by fun_prop
    exact (c.mul hs).sub hn

theorem clockPolynomial_eq (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 firstWidth) :
    clockPolynomial n t = Real.cos ((n:ℝ)*timePhase t) := by
  have fw : 0<firstWidth := by rw [width_dyadic]; positivity
  have id : 2*t/firstWidth-1 = Real.cos (timePhase t) := by
    apply Eq.symm
    apply Real.cos_arccos
    · linarith only [div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) ht.1) fw.le]
    · linarith only [(div_le_iff₀ fw).mpr
        (show 2*t≤2*firstWidth from mul_le_mul_of_nonneg_left ht.2 (by norm_num))]
  induction n using Nat.twoStepInduction with
  | zero => simp [clockPolynomial]
  | one => simpa only [clockPolynomial, Nat.cast_one, one_mul] using id
  | more n hn hs =>
    simp only [clockPolynomial, id, hn, hs]
    have prev : (n:ℝ)*timePhase t = ((n+1:ℕ):ℝ)*timePhase t - timePhase t := by
      push_cast; ring
    have nxt : ((n+2:ℕ):ℝ)*timePhase t = ((n+1:ℕ):ℝ)*timePhase t + timePhase t := by
      push_cast; ring
    rw [prev, nxt, Real.cos_add, Real.cos_sub]
    ring

def rateTerm (a : Raw) (t x : ℝ) := deriv (clockPolynomial a.time) t * a.derivativeTerm 0 0 x

private theorem rateTerm_cont (a : Raw) :
    Continuous (fun z : ℝ × ℝ => rateTerm a z.1 z.2) := by
  have c := (clockPolynomial_smooth a.time).continuous_deriv le_rfl
  have cs : Continuous (fun z : ℝ × ℝ => a.derivativeTerm 0 0 z.2) := by
    unfold Raw.derivativeTerm realPart
    fun_prop
  exact (c.comp continuous_fst).mul cs

private theorem rateTerm_deriv (a : Raw) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 firstWidth) :
    HasDerivAt (fun r => a.derivativeTerm 0 (timePhase r) x) (rateTerm a t x) t := by
  have d := ((clockPolynomial_smooth a.time).differentiable one_ne_zero t).hasDerivAt
  apply (d.mul_const (a.derivativeTerm 0 0 x)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  simp only [clockPolynomial_eq a.time (Ioo_subset_Icc_self hr), Raw.derivativeTerm,
    mul_zero, Real.cos_zero, mul_one]
  ring

def rawRate (l : List Raw) (den : ℕ) (t x : ℝ) : ℝ :=
  (l.map fun a => rateTerm a t x).sum / (den:ℝ)

theorem rawRate_cont (l : List Raw) (den : ℕ) :
    Continuous (fun z : ℝ × ℝ => rawRate l den z.1 z.2) := by
  have summ (v : List Raw) :
      Continuous (fun z : ℝ × ℝ => (v.map fun a => rateTerm a z.1 z.2).sum) := by
    induction v with
    | nil => exact continuous_const
    | cons a v ih => exact (rateTerm_cont a).add ih
  exact (summ l).div_const _

theorem rawRate_deriv (l : List Raw) (den : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 firstWidth) :
    HasDerivAt (fun r => spatialField l den 0 (timePhase r) 1 x) (rawRate l den t x) t := by
  have summ (v : List Raw) :
      HasDerivAt (fun r => (v.map fun a => a.derivativeTerm 0 (timePhase r) x).sum)
        (v.map fun a => rateTerm a t x).sum t := by
    induction v with
    | nil => exact hasDerivAt_const t (0:ℝ)
    | cons a v ih => exact (rateTerm_deriv a x ht).add ih
  simpa only [spatialField, rawRate, one_pow, one_mul] using (summ l).div_const (den:ℝ)

def archiveRate (t x : ℝ) : ℂ := rawRate angle (2^57) t x

theorem archiveRate_cont : Continuous (fun z : ℝ × ℝ => archiveRate z.1 z.2) :=
  Complex.continuous_ofReal.comp (rawRate_cont angle (2^57))

theorem archiveRate_deriv (i : ℕ) (hi : i < 4) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 duration) :
    HasDerivAt (fun r => archive ((i:ℝ)*duration+r) x)
      (archiveRate ((i:ℝ)*duration+t) x) t := by
  have hp := duration_pos
  have it : (i:ℝ) ≤ 3 := by exact_mod_cast (show i≤3 by omega)
  have mem : (i:ℝ)*duration+t ∈ Ioo 0 firstWidth := by
    have b := mul_le_mul_of_nonneg_right it hp.le
    have e : 4*duration=firstWidth := by unfold duration; ring
    exact ⟨add_pos_of_nonneg_of_pos (by positivity) ht.1, by linarith only [b,ht.2,e]⟩
  have d := ((rawRate_deriv angle (2^57) x mem).add_const Real.pi).ofReal_comp
  exact d.comp_const_add ((i:ℝ)*duration) t

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.archiveRate_deriv
