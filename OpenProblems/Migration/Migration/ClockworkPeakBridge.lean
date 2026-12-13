import Migration.FluxFinal
import Migration.QuarterLaurentSupport
import Migration.LaurentCosinePath
import Migration.LaurentBudgetTransfer

/-! Pass from a power polynomial in normalized time to a finite Laurent
series. The time degree alone controls the loss from RMS to supremum. -/

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate
open PhysicalModes GeometricRate
open MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

private def liftedTerm (k : ℤ) (c : ℂ) : ℕ → Laurent.Series
  | 0 => Finsupp.single (0,k) c
  | n+1 => Laurent.convolve (harmonic 1) (liftedTerm k c n)

private theorem liftedTerm_value (k : ℤ) (c : ℂ) (n : ℕ) (u x : ℝ) :
    Laurent.value (liftedTerm k c n) u x =
      c * (Real.cos u : ℂ)^n * direction ((k:ℝ)*x) := by
  induction n with
  | zero => simp [liftedTerm,Field.wave,direction]
  | succ n ih =>
    rw [liftedTerm,Laurent.value_convolve,value_harmonic,ih,Nat.cast_one,one_mul,pow_succ]
    ring

private theorem liftedTerm_box (k : ℤ) (c : ℂ) (n : ℕ) :
    Laurent.Box (n:ℤ) |k| (liftedTerm k c n) := by
  induction n with
  | zero => exact Laurent.Box.single (by simp) le_rfl _
  | succ n ih =>
    have h : Laurent.Box 1 0 (harmonic 1) :=
      (Laurent.Box.single (by norm_num) (by simp) _).add
        (Laurent.Box.single (by norm_num) (by simp) _)
    rw [liftedTerm]
    exact (h.product ih).mono (by omega) (by simp)

private def liftSeries : Series → Laurent.Series
  | [] => 0
  | z :: p => liftedTerm z.2.1 z.2.2 z.1 + liftSeries p

private theorem liftSeries_value (p : Series) (u x : ℝ) :
    Laurent.value (liftSeries p) u x = val p (Real.cos u) x := by
  induction p with
  | nil => rw [liftSeries,Laurent.value_zero,val_nil]
  | cons z p ih => rw [liftSeries,Laurent.value_add,liftedTerm_value,ih,val_cons]

private theorem liftSeries_degree {p : Series} (h : ∀ z ∈ p, z.1 ≤ 80) :
    ∀ k ∈ (liftSeries p).support, |k.1| ≤ 80 := by
  induction p with
  | nil => simp [liftSeries]
  | cons z p ih =>
    obtain ⟨hz,hp⟩ := List.forall_mem_cons.mp h
    intro k hk
    rw [liftSeries] at hk
    rcases Finset.mem_union.mp (Finsupp.support_add hk) with hk | hk
    · exact (liftedTerm_box z.2.1 z.2.2 z.1 k hk).1.trans (by omega)
    · exact ih hp k hk

private theorem reS_degree {p : Series} (h : ∀ z ∈ p, z.1 ≤ 80) :
    ∀ z ∈ reS p, z.1 ≤ 80 := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  rcases List.mem_append.mp hu with hu | hu
  · exact h u hu
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact h v hv

private theorem liftSeries_energy (p : Series) (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) :
    Laurent.timeEnergy (liftSeries (reS p)) y =
      average (fun x => (realVal p y x)^2) := by
  rw [Laurent.timeEnergy,Laurent.circleEnergy,average,div_eq_inv_mul]
  simp only [liftSeries_value,val_reS,Real.cos_arccos hy.1 hy.2,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

theorem moment_peak {p : Series} {A : ℝ} (pos : 0 < A)
    (deg : ∀ z ∈ p, z.1 ≤ 80) (h : moment p ≤ A^2)
    (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) :
    average (fun x => (realVal p y x)^2) ≤ (195*A)^2 := by
  have path : Laurent.CosinePath (liftSeries (reS p)) :=
    Laurent.CosinePath.of_time (val (reS p)) fun u => funext (liftSeries_value _ u)
  have eq : (∫ t in (-1:ℝ)..1, Laurent.timeEnergy (liftSeries (reS p)) t) =
      (∫ t in (-1:ℝ)..1, average (fun x => (realVal p t x)^2)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact fun {t} ht => liftSeries_energy p t ht
  have v := (Laurent.archived_budget pos path.clock
    (liftSeries_degree (reS_degree deg)) (by rwa [eq,moment_eq])).2.2.1 y
  rw [← liftSeries_energy p y hy,← Laurent.source_sq]
  exact pow_le_pow_left₀ v.1 (v.2.trans_eq (by ring)) 2

theorem defect_peak {F : Series} {p : AngularPiece} {A : ℝ} (pos : 0 < A)
    (deg : ∀ z ∈ loadS p.S F, z.1 ≤ 80) (h : moment (loadS p.S F) ≤ A^2)
    (hf : ∀ s x, p.f s x = realVal F (1-2*s/p.S) x + Real.pi)
    (s : ℝ) (hs : s ∈ Icc 0 p.S) : p.S * p.defectSize s ≤ 195*A := by
  have u : 2*s/p.S ≤ 2 := (div_le_iff₀ p.size).mpr (by linarith [hs.2])
  have v : 0 ≤ 2*s/p.S := div_nonneg (by linarith [hs.1]) p.size.le
  have e : average (fun x => (realVal (loadS p.S F) (1-2*s/p.S) x)^2) =
      (p.S * p.defectSize s)^2 := by
    rw [mul_pow,p.size_sq,average,average,← mul_div_assoc,← intervalIntegral.integral_const_mul]
    apply congrArg (fun r : ℝ => r/period)
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le period_pos.le] at hx
    exact congrArg (fun r : ℝ => r^2) (load_eq hf s x hx) |>.trans (mul_pow ..)
  apply le_of_sq_le_sq _ (by positivity)
  exact e.symm.trans_le (moment_peak pos deg h _ ⟨by linarith,by linarith⟩)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.moment_peak
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.defect_peak
