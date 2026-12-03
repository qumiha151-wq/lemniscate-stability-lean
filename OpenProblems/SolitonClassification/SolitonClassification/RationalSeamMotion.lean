import SolitonClassification.RationalSeamCurvature
import SolitonClassification.SixfoldSeamMotion
import SolitonClassification.SixfoldSectorGluing

noncomputable section
open Set Complex SolitonClassification.Rotating ClosedSimilarity.SixfoldSector
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape

private theorem polar_state (u : Triple) (s : ℝ) :
    Geometry.plotted u s=(⟨-rotatingP (seed u) s,rotatingQ (seed u) s⟩:ℂ)*
      phase (rotatingAngle (seed u) s) := rfl

theorem plotted_continuous (u : Triple) : Continuous (Geometry.plotted u) := by
  let a:=seed u
  have ct : Continuous (rotatingTrajectory a) :=
    continuous_iff_continuousAt.mpr fun s=>(rotatingTrajectory_derivative a s).continuousAt
  have c (i : Fin 6) : Continuous (fun s=>rotatingTrajectory a s i) := (continuous_apply i).comp ct
  have e : Geometry.plotted u=fun s=>((-(rotatingTrajectory a s 2):ℝ):ℂ)*phase (rotatingTrajectory a s 5)+
      ((rotatingTrajectory a s 3:ℝ):ℂ)*I*phase (rotatingTrajectory a s 5) := by
    funext s
    rw [polar_state,←add_mul]
    congr 1
    change (⟨-rotatingTrajectory a s 2,rotatingTrajectory a s 3⟩:ℂ)=_
    apply Complex.ext <;> simp
  rw [e]
  unfold phase
  fun_prop (disch := apply c)

theorem plotted_end_for_angle {u : Triple} {δ : ℝ} (root : residual δ u=0) :
    Geometry.plotted u (u 2)=((-rotatingP (seed u) (u 2):ℝ):ℂ)*phase δ := by
  have q : rotatingQ (seed u) (u 2)=0 := congrFun root 1
  have a : rotatingAngle (seed u) (u 2)=δ := sub_eq_zero.mp (show rotatingAngle (seed u) (u 2)-δ=0 from congrFun root 2)
  rw [polar_state,q,a]
  rfl

theorem plotted_int_shift {u : Triple} (hu : u∈box) {δ : ℝ} (root : residual δ u=0)
    (n : ℤ) (s : ℝ) : Geometry.plotted u (s+(n:ℝ)*(2*u 2))=
      phase ((n:ℝ)*(2*δ))*Geometry.plotted u s := by
  let a:=seed u
  let P:=2*u 2
  let d:=2*δ
  let θ:=rotatingAngle a
  let f x:=P*θ x-x*d
  have ret:=variable_seam_return root
  have drift (s : ℝ) : θ (s+P)=θ s+d := rotatingTrajectory_angle_shift ret s
  have periodic : Function.Periodic f P := by intro x;dsimp only [f];rw [drift];ring
  have eq:=(periodic.int_mul n) s
  change P*θ (s+(n:ℝ)*P)-(s+(n:ℝ)*P)*d=P*θ s-s*d at eq
  have nonzero : P≠0 := (show 0<P by dsimp [P];linarith [time_positive hu]).ne'
  have angle : θ (s+(n:ℝ)*P)=θ s+(n:ℝ)*d := by
    apply (mul_right_inj' nonzero).mp
    linear_combination eq
  have pp : Function.Periodic (rotatingP a) P := rotatingTrajectory_coordinate_periodic ret 2 (by decide)
  have pq : Function.Periodic (rotatingQ a) P := rotatingTrajectory_coordinate_periodic ret 3 (by decide)
  rw [polar_state,polar_state]
  change (⟨-rotatingP a (s+(n:ℝ)*P),rotatingQ a (s+(n:ℝ)*P)⟩:ℂ)*phase (θ (s+(n:ℝ)*P))=_
  rw [pp.int_mul n,pq.int_mul n,angle,phase_add]
  change _=phase ((n:ℝ)*d)*((⟨-rotatingP a s,rotatingQ a s⟩:ℂ)*phase (θ s))
  ring

end ClosedSimilarity.AxisReturn.Sixfold.Tape
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.plotted_int_shift
