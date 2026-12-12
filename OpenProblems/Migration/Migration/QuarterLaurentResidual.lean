import Migration.QuarterLaurentArchive

/-! The exact finite Laurent expression of the physical residual on each of the
four windows. No norm bound or arithmetic certificate is needed for this identity. -/

noncomputable section
open Set
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel Laurent AngleRecovery AngularReality PhysicalModes
set_option maxHeartbeats 800000

def slopeSeries : Series := dx archiveSeries
def secondSeries : Series := dx slopeSeries
def fourthSeries : Series := dx (dx secondSeries)
def squareSeries : Series := convolve slopeSeries slopeSeries
def stressSeries : Series :=
  convolve secondSeries secondSeries - scale (1/2) (convolve squareSeries squareSeries)

def forcingSeries (p : Series) : Series :=
  convolve slopeSeries p - scale (5/2) (convolve squareSeries secondSeries)
    - fourthSeries - archiveRateSeries

def residualSeries : Series := forcingSeries (primitive stressSeries)

theorem native_time (i : ℕ) (hi : i<4) (t : ℝ) (ht : t ∈ Icc 0 duration) :
    (i:ℝ)*duration+t ∈ Icc 0 firstWidth := by
  have hp := duration_pos
  have it : (i:ℝ) ≤ 3 := by exact_mod_cast (show i≤3 by omega)
  have b := mul_le_mul_of_nonneg_right it hp.le
  have e : 4*duration=firstWidth := by unfold duration; ring
  exact ⟨add_nonneg (by positivity) ht.1, by linarith only [b,ht.2,e]⟩

private theorem jets (t : ℝ) :
    value slopeSeries (timePhase t) = deriv (archive t) ∧
    value secondSeries (timePhase t) = deriv (deriv (archive t)) ∧
    value fourthSeries (timePhase t) = iteratedDeriv 4 (archive t) := by
  have d₁ : deriv (archive t) = value slopeSeries (timePhase t) := by
    rw [←show (fun x => value archiveSeries (timePhase t) x + (Real.pi:ℂ)) =
      archive t from funext (value_archiveSeries t)]
    exact funext fun x => ((value_dx _ _ x).add_const _).deriv
  have d (p : Series) : deriv (value p (timePhase t)) = value (dx p) (timePhase t) :=
    funext fun x => (value_dx _ _ x).deriv
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,d₁,d]
  exact ⟨trivial,rfl,rfl⟩

theorem value_residualSeries (i : ℕ) (hi : i<4) (t : ℝ) (ht : t ∈ Icc 0 duration) :
    value residualSeries (timePhase ((i:ℝ)*duration+t)) = physicalResidual ((i:ℝ)*duration+t) := by
  let τ := (i:ℝ)*duration+t
  let u : Icc (0:ℝ) duration := ⟨t,ht⟩
  let a := archivePath i
  let f := realArchive τ
  have sm : ContDiff ℝ 4 f := Complex.reCLM.contDiff.comp ((archiveSlab i).smooth u)
  have re : reconstructedAngle a u = fun s => (f s:ℂ) := (archive_reconstruction i u).symm
  have arc : archive τ = reconstructedAngle a u := archive_reconstruction i u
  obtain ⟨d₁,d₂,d₄⟩ := jets τ
  rw [arc] at d₁ d₂ d₄
  have v : value slopeSeries (timePhase τ) = Field.field (Field.tangentRate a) u :=
    d₁.trans (funext fun s => (Field.first_angle_deriv a u s).deriv)
  have w : value secondSeries (timePhase τ) = Field.field (Field.secondRate a) u := by
    rw [d₂,←d₁,v]
    exact funext fun s => (Field.second_angle_deriv a u s).deriv
  have same : value stressSeries (timePhase τ) = Field.field (Field.stressSpectrum a) u := by
    funext x
    simp only [stressSeries,squareSeries,value_sub,value_convolve,value_scale,v,w,Field.stress_field]
    ring
  have pr := (value_primitive _ _ _ _ same).trans (spectral_primitive a u f sm re)
  obtain ⟨one,two⟩ := spectral_first_two a u f sm re
  rw [one] at v
  rw [two] at w
  rw [re,cast_angular_jet sm (le_refl 4)] at d₄
  have rt := native_time i hi t ht
  change value residualSeries (timePhase τ) = fun s => (phaseRate f s:ℂ) - archiveRate τ s
  funext x
  rw [residualSeries,forcingSeries,value_sub,value_sub,value_sub,value_convolve,value_scale,
    value_convolve,squareSeries,value_convolve,v,w,d₄,pr,value_archiveRateSeries rt,phaseRate]
  push_cast
  ring

theorem coeff_residualSeries (i : ℕ) (hi : i<4) (t : ℝ) (ht : t ∈ Icc 0 duration) (n : ℤ) :
    coeff (physicalResidual ((i:ℝ)*duration+t)) n = residualSeries.sum fun k z =>
      if n=k.2 then z*Field.wave k.1 (timePhase ((i:ℝ)*duration+t)) else 0 := by
  rw [←value_residualSeries i hi t ht,coeff_value]

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.value_residualSeries
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.coeff_residualSeries
