import Migration.QuarterCombined
import Migration.FourierWienerInitialJump
import Migration.AngularSmoothData

noncomputable section
open Set
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel
open PhysicalModes OneSided Quarter ExactInitial
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000

def archive (t x : ℝ) : ℂ :=
  ((spatialField angle (2^57) 0 (timePhase t) 1 x + Real.pi : ℝ) : ℂ)

private theorem archive_cont_for (f : ℝ × ℝ → ℝ) (c : Continuous f) (t : ℝ) :
    Continuous (fun x : ℝ => ((f (x,t)+Real.pi : ℝ) : ℂ)) := by
  exact Complex.continuous_ofReal.comp ((c.comp (show Continuous (fun x : ℝ => (x,t)) from
    continuous_id.prodMk continuous_const)).add continuous_const)

theorem archive_cont (t : ℝ) : Continuous (archive t) :=
  archive_cont_for _ (spatial_joint angle (2^57) 0 timePhase phase_continuous) t

def initialModes {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) : Data :=
  phaseData (fun x => (launchPhase D ab x:ℂ))
    (fun x=>congrArg Complex.ofReal ((launch_regular_periodic D ab per).2 x))
    (Complex.ofRealCLM.contDiff.comp (launch_regular_periodic D ab per).1)

theorem Kbound : (1:ℝ)≤2048 := by norm_num

theorem archive_start {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) (start : D.position a=curve) (z : Data)
    (hz : ∀ n : ℤ, z n=(1+(n:ℝ)^2) • coeff (archive 0) n) :
    ‖encode Kbound (initialModes D ab per-z)‖≤budget 0 := by
  let f := fun x => (launchPhase D ab x:ℂ)
  have cf : Continuous f := Complex.continuous_ofReal.comp (launch_regular_periodic D ab per).1.continuous
  have jump := (actual_initial_wiener D ab per start).2
  rw [encode_norm]
  refine le_trans (le_of_eq ?_) jump
  apply tsum_congr
  intro n
  have sub : coeff (fun x=>f x-archive 0 x) n=coeff f n-coeff (archive 0) n := by
    simp only [PhysicalModes.coeff_integral,mul_sub]
    rw [intervalIntegral.integral_sub (f:=fun s=>character n s*f s) (g:=fun s=>character n s*archive 0 s)
      (((character_cont n).mul cf).intervalIntegrable ..)
      (((character_cont n).mul (archive_cont 0)).intervalIntegrable ..),smul_sub]
  change factor 2048 n * ‖(1+(n:ℝ)^2) • coeff f n - z n‖=_
  rw [hz,←smul_sub,←sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<1+(n:ℝ)^2)]
  rw [factor,←mul_assoc,div_mul_cancel₀ _ (by positivity : 1+(n:ℝ)^2≠0)]
  simp only [archive,f,phase_left,Complex.ofReal_sub,QuarterHeat.weight]

def duration := firstWidth/4
theorem duration_pos : 0<duration := by norm_num [duration,firstWidth]

def traces (A : ℕ → Spectrum duration) : Prop :=
  ∀ i : ℕ, i<4 → ∀ (t : Icc (0:ℝ) duration) (n : ℤ),
    slice (A i) t n=(1+(n:ℝ)^2) • coeff (archive (i*duration+t.val)) n

/-- Only local integral defects and local Lipschitz estimates are required
once the path has been identified with the archived Fourier coefficients. -/
theorem archived_solution {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) (start : D.position a=curve)
    (A : ℕ → Spectrum duration) (data : traces A)
    (steps : ∀ i : ℕ, i<4 → StepBounds duration_pos Kbound (A i) radius defectBudget lipBudget) :
    ∃ z : Spectrum (4*duration),
      picard (by have := duration_pos; positivity) (initialModes D ab per) z=z ∧
      (∀ y, picard (show 0<4*duration by have := duration_pos; positivity)
        (initialModes D ab per) y=y → y=z) ∧
      ∀ i : ℕ, i<4 → ∀ (t : Icc (0:ℝ) duration) (u : Icc (0:ℝ) (4*duration)),
        u.val=(i:ℝ)*duration+t.val →
        ‖encode Kbound (slice z u-slice (A i) t)‖≤budget (i+1) := by
  apply combined duration_pos Kbound A
  refine ⟨archive_start D ab per start _ ?_,steps,?_⟩
  · intro n
    simpa only [Nat.cast_zero,zero_mul,zero_add,startTime] using data 0 (by decide) (startTime duration_pos) n
  · intro i hi
    apply Subtype.ext
    funext n
    change slice (A i) (endTime duration_pos) n=slice (A (i+1)) (startTime duration_pos) n
    rw [data i (by omega),data (i+1) (by omega)]
    have e : (i:ℝ)*duration+(endTime duration_pos).val =
        ((i+1:ℕ):ℝ)*duration+(startTime duration_pos).val := by
      simp only [endTime,startTime,Nat.cast_add,Nat.cast_one]; ring
    rw [e]

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.archived_solution
