import Migration.RestartFieldCoefficient

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.ExactInitial.ResidualL2
open MigrationGeometry.RestartDuhamel.Field

abbrev Row := ℤ × ℤ × ℤ
def amplitude (q : Row) : ℂ := (q.2.1:ℂ)+(q.2.2:ℂ)*Complex.I
def signal (v : List Row) (x:ℝ) : ℂ :=
  (v.map (fun q=>amplitude q * Complex.exp ((q.1:ℂ)*((x:ℂ)*Complex.I)))).sum
def energy (v : List Row) : ℤ := (v.map (fun q=>q.2.1^2+q.2.2^2)).sum
def coeffs : List Row → ℤ → ℂ
  | [], _ => 0
  | q::v, n => (if q.1=n then amplitude q else 0)+coeffs v n

private theorem signal_cons (q:Row) (v:List Row) (x:ℝ) :
    signal (q::v) x=amplitude q*wave q.1 x+signal v x := by
  simp only [signal,List.map_cons,List.sum_cons,wave]
  push_cast
  rw [mul_assoc]

theorem signal_continuous (v:List Row) : Continuous (signal v) := by
  induction v with
  | nil => exact continuous_const
  | cons q v ih =>
    simp_rw [show signal (q::v)=fun x=>amplitude q*wave q.1 x+signal v x from funext (signal_cons q v)]
    exact (continuous_const.mul (by unfold wave; fun_prop)).add ih

private theorem coeff_add (n:ℤ) {f g:ℝ→ℂ} (cf:Continuous f) (cg:Continuous g) :
    fourierCoeffOn period_pos (fun x=>f x+g x) n =
    fourierCoeffOn period_pos f n+fourierCoeffOn period_pos g n := by
  simp only [coeff_integral,mul_add]
  have w:Continuous (wave (-n)):=by unfold wave; fun_prop
  rw [intervalIntegral.integral_add (f:=fun x=>wave (-n) x*f x) (g:=fun x=>wave (-n) x*g x)
    ((w.mul cf).intervalIntegrable ..) ((w.mul cg).intervalIntegrable ..),smul_add]

private theorem coeff_signal (v:List Row) (n:ℤ) :
    fourierCoeffOn period_pos (signal v) n=coeffs v n := by
  induction v with
  | nil => simp [coeff_integral,signal,coeffs]
  | cons q v ih =>
    rw [show signal (q::v)=fun x=>amplitude q*wave q.1 x+signal v x from funext (signal_cons q v),
      coeff_add n (f:=fun x=>amplitude q*wave q.1 x) (by unfold wave; fun_prop) (signal_continuous v),
      fourierCoeffOn.const_mul,coeff_wave,ih]
    by_cases eq:q.1=n
    · subst n; simp [coeffs]
    · simp [coeffs,eq]

private theorem coeff_absent (v:List Row) (n:ℤ) (hn:n∉v.map Prod.fst) : coeffs v n=0 := by
  induction v with
  | nil => rfl
  | cons q v ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at hn
    simp [coeffs,Ne.symm hn.1,ih hn.2]

private theorem amplitude_sq (q:Row) :
    ‖amplitude q‖^2=((q.2.1^2+q.2.2^2:ℤ):ℝ) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [amplitude,pow_two]

private theorem coeff_energy (v:List Row) (distinct:(v.map Prod.fst).Nodup) :
    HasSum (fun n=>‖coeffs v n‖^2) (energy v:ℝ) := by
  induction v with
  | nil => simp [coeffs,energy]
  | cons q v ih =>
    simp only [List.map_cons,List.nodup_cons] at distinct
    have one:=hasSum_ite_eq q.1 (‖amplitude q‖^2)
    have h:=one.add (ih distinct.2)
    have eq (n:ℤ) : ‖coeffs (q::v) n‖^2 =
        (if n=q.1 then ‖amplitude q‖^2 else 0)+‖coeffs v n‖^2 := by
      by_cases e:n=q.1
      · subst n; simp [coeffs,coeff_absent _ _ distinct.1]
      · simp [coeffs,e,Ne.symm e]
    simp_rw [eq]
    simpa [energy,amplitude_sq,eq_comm] using h

private theorem parseval {f:ℝ→ℂ} (cf:Continuous f) :
    HasSum (fun n=>‖fourierCoeffOn period_pos f n‖^2)
      (period⁻¹ * ∫x in 0..period,‖f x‖^2) := by
  have lp:MemLp f 2 (volume.restrict (Ioc 0 period)) :=
    (memLp_two_iff_integrable_sq_norm cf.aestronglyMeasurable).mpr
      ((cf.norm.pow 2).intervalIntegrable 0 period).1
  simpa only [sub_zero,smul_eq_mul] using hasSum_sq_fourierCoeffOn period_pos lp

theorem signal_energy (v:List Row) (distinct:(v.map Prod.fst).Nodup) :
    period⁻¹ * (∫x in 0..period,‖signal v x‖^2)=(energy v:ℝ) := by
  have h:=parseval (signal_continuous v)
  simp_rw [coeff_signal] at h
  exact h.unique (coeff_energy v distinct)

/-- The phase can cause cancellation. Its unit norm allows the full finite
    Fourier residual to be certified through its exact squared energy. -/
theorem unit_mean_sq (v:List Row) (distinct:(v.map Prod.fst).Nodup)
    (T:ℝ→ℂ) (cT:Continuous T) (unit:∀x,‖T x‖=1) :
    ‖period⁻¹ • (∫x in 0..period,T x*signal v x)‖^2 ≤ (energy v:ℝ) := by
  have h:=parseval (cT.mul (signal_continuous v))
  have le:=h.summable.le_tsum (0:ℤ) (fun n _=>sq_nonneg _)
  rw [h.tsum_eq] at le
  simp only [coeff_integral,neg_zero,wave,Int.cast_zero,zero_mul,Complex.ofReal_zero,
    Complex.exp_zero,one_mul,one_div,Pi.mul_apply,norm_mul,unit] at le
  exact le.trans_eq (signal_energy v distinct)

end MigrationGeometry.RestartDuhamel.ExactInitial.ResidualL2
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.ResidualL2.unit_mean_sq
