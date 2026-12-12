import SolitonClassification.AngleFirstPhysical
import SolitonClassification.AngleFirstPhase

noncomputable section
open Real MeasureTheory
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open FullPeriod

private theorem same_period_average {L : ℝ} (t : ℝ)
    (θ : ℝ → ℝ) (per : Function.Periodic θ L)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : ℝ → E) :
    (∫ s in (0:ℝ)..L,G (θ (s+t))) = ∫ s in (0:ℝ)..L,G (θ s) := by
  have h : Function.Periodic (fun x => G (θ x)) L := by
    intro s
    simp only [per s]
  rw [intervalIntegral.integral_comp_add_right (f:=fun s => G (θ s)),
    zero_add,add_comm L t,h.intervalIntegral_add_eq t 0,zero_add]

/-- Phase selection by translating the arclength parameter. The result
has mean zero and positive real first coefficient. -/
theorem normalized_angle (C : ClosedUnitFrenetCurve)
    (zero : (∫s in (0:ℝ)..C.period,C.positionCurvature s) = 0)
    (energy : C.period*(∫s in (0:ℝ)..C.period,C.positionCurvature s^2) ≤ 36*π) :
    ∃ (t a : ℝ) (φ : ℝ → ℝ), 0 < a ∧
      (∀ s,φ s = centeredAngle C.period C.positionCurvature (s+t)) ∧
      (∀ s, HasDerivAt φ (C.positionCurvature (s+t)) s) ∧
      Function.Periodic φ C.period ∧
      (∫ s in (0:ℝ)..C.period,φ s) = 0 ∧
      (∫ s in (0:ℝ)..C.period,Complex.exp ((φ s:ℂ)*Complex.I)) = 0 ∧
      fourierCoeffOn C.period_pos (fun s => (φ s:ℂ)) 1 = (a:ℂ) ∧
      let V := C.period⁻¹*(∫ s in (0:ℝ)..C.period,φ s^2)
      π^2/4 ≤ V ∧ V ≤ 9/π ∧ 0 ≤ V-2*a^2 ∧ V-2*a^2 < 0.365^2 ∧
      1.527^2 < 2*a^2 ∧ 2*a^2 < 1.693^2 := by
  let θ := centeredAngle C.period C.positionCurvature
  obtain ⟨dθ,per,avg,closed,floor,cap,tail,small,lo,hi⟩ :=
    C.zero_turn_first_harmonic zero energy
  obtain ⟨t,a,ap,ma,phase⟩ := positive_phase C.period_pos θ per
    ((show (0:ℝ) < 1.527^2 by norm_num).trans lo)
  let φ := fun s => θ (s+t)
  have dφ (s : ℝ) : HasDerivAt φ (C.positionCurvature (s+t)) s := by
    apply ((dθ (s+t)).comp s ((hasDerivAt_id' s).add_const t)).congr_deriv
    ring
  have hp : Function.Periodic φ C.period := by
    intro s
    dsimp only [φ]
    rw [add_right_comm]
    exact per _
  have integral : (∫ s in (0:ℝ)..C.period,φ s) = 0 :=
    (same_period_average t θ per id).trans avg
  have c : (∫ s in (0:ℝ)..C.period,Complex.exp ((φ s:ℂ)*Complex.I)) = 0 :=
    (same_period_average t θ per (fun x => Complex.exp ((x:ℂ)*Complex.I))).trans closed
  refine ⟨t,a,φ,ap,fun _ => rfl,dφ,hp,integral,c,phase,?_⟩
  have sq : (∫ s in (0:ℝ)..C.period,φ s^2) = ∫ s in (0:ℝ)..C.period,θ s^2 :=
    same_period_average t θ per (fun x => x^2)
  dsimp only
  rw [sq,←ma]
  exact ⟨floor,cap,tail,small,lo,hi⟩

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.normalized_angle
