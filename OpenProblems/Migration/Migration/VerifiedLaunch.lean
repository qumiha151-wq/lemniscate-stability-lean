import Migration.ThirdVerified

/-! From all three verified comparisons to a full-interval residual
estimate and a first-slab tracking theorem for arbitrary incoming data. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel Laurent PhysicalModes OneSided Quarter ExactInitial
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
set_option maxHeartbeats 1100000

theorem verified_quadratic : QuadraticTest approxSquare approxPrim approxMean approxResidual :=
  verified_words first_verified second_verified third_verified

theorem verified_residual_mass : mass residualSeries ≤ 45 :=
  verified_quadratic.residual_mass

theorem verified_envelope (n : ℤ) (u : Set.Icc (0:ℝ) (4*duration)) :
    ‖coeff (physicalResidual u.val) n‖ ≤ peak residualSeries n := by
  have h : ∃ i : ℕ, i<4 ∧ (i:ℝ)*duration≤u.val ∧ u.val≤(i:ℝ)*duration+duration := by
    obtain ⟨lo,hi⟩ := u.property
    by_cases a : u.val≤duration
    · exact ⟨0,by decide,by simpa using lo,by simpa using a⟩
    by_cases b : u.val≤2*duration
    · exact ⟨1,by decide,by norm_num;linarith,by norm_num;linarith⟩
    by_cases c : u.val≤3*duration
    · exact ⟨2,by decide,by norm_num;linarith,by norm_num;linarith⟩
    exact ⟨3,by decide,by norm_num;linarith,by norm_num;linarith⟩
  obtain ⟨i,hi,lo,up⟩ := h
  have ht : u.val-(i:ℝ)*duration∈Set.Icc 0 duration := ⟨by linarith,by linarith⟩
  have e := value_residualSeries i hi _ ht
  rw [show (i:ℝ)*duration+(u.val-(i:ℝ)*duration)=u.val by ring] at e
  rw [←e]
  exact coeff_le_peak _ _ _

def residualSup (n : ℤ) : ℝ :=
  ⨆ u : Set.Icc (0:ℝ) (4*duration), ‖coeff (physicalResidual u.val) n‖

/-- Sum of the separate time suprema, over all spatial frequencies. -/
theorem verified_residual_sup : Summable residualSup ∧ (∑' n, residualSup n) ≤ 45 := by
  let t : Set.Icc (0:ℝ) (4*duration) := ⟨0,le_rfl,by have := duration_pos; positivity⟩
  let _ : Nonempty (Set.Icc (0:ℝ) (4*duration)) := ⟨t⟩
  have low (n : ℤ) : 0 ≤ residualSup n := by
    unfold residualSup
    have b : BddAbove (Set.range (fun u : Set.Icc (0:ℝ) (4*duration) =>
        ‖coeff (physicalResidual u.val) n‖)) := by
      refine ⟨peak residualSeries n,?_⟩
      rintro _ ⟨u,rfl⟩
      exact verified_envelope n u
    exact (norm_nonneg _).trans (le_ciSup b t)
  have up (n : ℤ) : residualSup n ≤ peak residualSeries n :=
    ciSup_le (verified_envelope n)
  have big := peak_hasSum residualSeries
  have sm := Summable.of_nonneg_of_le low up big.summable
  exact ⟨sm,(sm.tsum_le_tsum up big.summable).trans
    (big.tsum_eq.le.trans verified_residual_mass)⟩

theorem verified_steps (i : ℕ) (hi : i<4) :
    StepBounds duration_pos Kbound (archivePath i) radius defectBudget lipBudget :=
  step_of_physical i hi (residualTest_of_quadratic verified_quadratic i hi) (archive_change i)

theorem verified_launch (d : Data)
    (initial : ‖encode Kbound (d-slice (archivePath 0) (startTime duration_pos))‖≤budget 0) :
    ∃ z : Spectrum (4*duration),
      picard (by have := duration_pos; positivity) d z=z ∧
      (∀ y, picard (show 0<4*duration by have := duration_pos; positivity) d y=y → y=z) ∧
      ∀ i : ℕ, i<4 → ∀ (t : Set.Icc (0:ℝ) duration) (s : Set.Icc (0:ℝ) (4*duration)),
        s.val=(i:ℝ)*duration+t.val →
        ‖encode Kbound (slice z s-slice (archivePath i) t)‖≤budget (i+1) := by
  apply combined duration_pos Kbound
  refine ⟨initial,verified_steps,?_⟩
  intro i hi
  apply Subtype.ext
  funext n
  change slice (archivePath i) (endTime duration_pos) n =
    slice (archivePath (i+1)) (startTime duration_pos) n
  rw [archive_traces i (by omega), archive_traces (i+1) (by omega)]
  have e : (i:ℝ)*duration+(endTime duration_pos).val=
      ((i+1:ℕ):ℝ)*duration+(startTime duration_pos).val := by
    simp only [endTime,startTime,Nat.cast_add,Nat.cast_one]
    ring
  rw [e]

theorem verified_end (d : Data)
    (initial : ‖encode Kbound (d-slice (archivePath 0) (startTime duration_pos))‖≤budget 0)
    (z : Spectrum (4*duration)) (hz : picard (by have := duration_pos; positivity) d z=z) :
    ‖encode Kbound (slice z (endTime (by have := duration_pos; positivity)) -
      slice (archivePath 3) (endTime duration_pos))‖ < 6/10^9 := by
  obtain ⟨x,_,uniq,track⟩ := verified_launch d initial
  rw [uniq _ hz]
  apply lt_of_le_of_lt _ (budget_tight (3+1) (by decide))
  apply track 3 (by decide) (endTime duration_pos)
  simp only [endTime]
  push_cast
  ring

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.verified_residual_sup
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.verified_launch
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.verified_end
