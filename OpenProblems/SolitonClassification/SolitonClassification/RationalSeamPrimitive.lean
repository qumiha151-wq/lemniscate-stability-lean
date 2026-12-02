import SolitonClassification.RationalSeamCurvature
import SolitonClassification.SixfoldActualHalfArc
import Mathlib.RingTheory.Coprime.Lemmas

noncomputable section
open Set SolitonClassification.Rotating
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape

private theorem global_tube {u : Triple} (hu : u∈box) {δ : ℝ} (root : residual δ u=0) :
    ∀s,rotatingTrajectory (seed u) s∈outerTube := by
  apply rotatingTrajectory_global_tube (time_positive hu) (variable_seam_return root)
  have pos {s : ℝ} (hs : s∈Icc 0 (u 2)) : rotatingTrajectory (seed u) s∈outerTube := by
    apply outerTube_of_margin (actual_tube_of_chain broad_trajectory u hu s hs)
    simp
  intro s hs
  by_cases z : 0≤s
  · exact pos ⟨z,hs.2⟩
  · have eq:=symmetric_trajectory (u 1) (u 0) (-s)
    change rotatingTrajectory (seed u) (-(-s))=flip (rotatingTrajectory (seed u) (-s)) at eq
    rw [neg_neg] at eq
    rw [eq]
    simpa [outerTube,flip] using pos (s:=-s) ⟨by linarith,by linarith [hs.1]⟩

private theorem angle_on_lattice {u : Triple} (hu : u∈box) {δ : ℝ}
    (root : residual δ u=0) (n : ℤ) :
    rotatingAngle (seed u) ((n:ℝ)*(2*u 2))=(n:ℝ)*(2*δ) := by
  let P:=2*u 2
  let d:=2*δ
  let θ:=rotatingAngle (seed u)
  let f s:=P*θ s-s*d
  have drift (s : ℝ) : θ (s+P)=θ s+d := rotatingTrajectory_angle_shift (variable_seam_return root) s
  have per : Function.Periodic f P := by intro s;dsimp only [f];rw [drift];ring
  have eq:=per.int_mul_eq n
  change P*θ ((n:ℝ)*P)-((n:ℝ)*P)*d=P*θ 0-0*d at eq
  have zero : θ 0=0 := by simp [θ,rotatingAngle,seed,start,rotatingTrajectory_zero]
  rw [zero] at eq
  have ne : P≠0 := (show 0<P by dsimp [P];linarith [time_positive hu]).ne'
  apply (mul_right_inj' ne).mp
  change P*θ ((n:ℝ)*P)=P*((n:ℝ)*d)
  linarith only [eq,show (n:ℝ)*P*d=P*((n:ℝ)*d) by ring]

/-- Any real period of the physical coordinates is a whole number of reflected
pairs. Their net seam rotation is an integer multiple of a full turn. -/
theorem position_period_obstruction {u : Triple} (hu : u∈box) {δ H : ℝ}
    (root : residual δ u=0) (px : Function.Periodic (rotatingX (seed u)) H)
    (py : Function.Periodic (rotatingY (seed u)) H) :
    ∃n m : ℤ,H=(n:ℝ)*(2*u 2) ∧ (n:ℝ)*(2*δ)=(m:ℝ)*(2*Real.pi) := by
  let a:=seed u
  let P:=2*u 2
  have ret:=variable_seam_return root
  have pk : Function.Periodic (rotatingK a) H := by
    intro s
    rw [←rotating_position_curvature (global_tube hu root),←rotating_position_curvature (global_tube hu root)]
    rw [CurvaturePeriod.periodic_deriv px,CurvaturePeriod.periodic_deriv py,
      CurvaturePeriod.periodic_deriv (CurvaturePeriod.periodic_deriv px),
      CurvaturePeriod.periodic_deriv (CurvaturePeriod.periodic_deriv py)]
  obtain ⟨n,hn⟩:=(curvature_periods_of_seam hu root H).mp pk
  have pp : Function.Periodic (rotatingP a) P := rotatingTrajectory_coordinate_periodic ret 2 (by decide)
  have pq : Function.Periodic (rotatingQ a) P := rotatingTrajectory_coordinate_periodic ret 3 (by decide)
  have pp0 : rotatingP a 0= -u 0 := by simp [a,rotatingP,seed,start,rotatingTrajectory_zero]
  have pq0 : rotatingQ a 0=0 := by simp [a,rotatingQ,seed,start,rotatingTrajectory_zero]
  have pa0 : rotatingAngle a 0=0 := by simp [a,rotatingAngle,seed,start,rotatingTrajectory_zero]
  have yy:=py.eq
  rw [hn] at yy
  change rotatingQ a ((n:ℝ)*P)*Real.sin (rotatingAngle a ((n:ℝ)*P))+
    rotatingP a ((n:ℝ)*P)*Real.cos (rotatingAngle a ((n:ℝ)*P))=
    rotatingQ a 0*Real.sin (rotatingAngle a 0)+rotatingP a 0*Real.cos (rotatingAngle a 0) at yy
  rw [pp.int_mul_eq n,pq.int_mul_eq n,pp0,pq0,pa0,angle_on_lattice hu root] at yy
  have c : Real.cos ((n:ℝ)*(2*δ))=1 := by
    apply (mul_right_inj' (neg_ne_zero.mpr (sixfold_seam_radii hu).1.ne')).mp
    simpa using yy
  obtain ⟨m,ang⟩:=(Real.cos_eq_one_iff _).mp c
  exact ⟨n,m,hn,ang.symm⟩

/-- In lowest terms the geometric period group is exactly the integer multiples
of q reflected pairs. This rules out multiple traversals for the actual position. -/
theorem position_periods_of_rational_seam {u : Triple} (hu : u∈box) {δ : ℝ}
    (root : residual δ u=0) {p q : ℕ} (cop : p.Coprime q)
    (hol : (q:ℝ)*(2*δ)=(p:ℝ)*(2*Real.pi)) (H : ℝ) :
    (Function.Periodic (rotatingX (seed u)) H ∧ Function.Periodic (rotatingY (seed u)) H) ↔
      ∃j : ℤ,H=(j:ℝ)*((q:ℝ)*(2*u 2)) := by
  have ret:=variable_seam_return root
  constructor
  · rintro ⟨px,py⟩
    obtain ⟨n,m,hn,angle⟩:=position_period_obstruction hu root px py
    have rel : (n:ℝ)*(p:ℝ)=(q:ℝ)*(m:ℝ) := by
      apply (mul_left_inj' (show (2*Real.pi)≠0 by positivity)).mp
      calc (n:ℝ)*(p:ℝ)*(2*Real.pi)=(n:ℝ)*((p:ℝ)*(2*Real.pi)) := by ring
        _=(q:ℝ)*((n:ℝ)*(2*δ)) := by rw [←hol];ring
        _=(q:ℝ)*(m:ℝ)*(2*Real.pi) := by rw [angle];ring
    have eqZ : n*(p:ℤ)=(q:ℤ)*m := by exact_mod_cast rel
    have dvd : (q:ℤ)∣n := cop.symm.isCoprime.dvd_of_dvd_mul_right ⟨m,eqZ⟩
    obtain ⟨j,ej⟩:=dvd
    refine ⟨j,?_⟩
    rw [hn,ej];push_cast;ring
  · rintro ⟨j,rfl⟩
    have h:=rotating_position_periodic ret q (p:ℤ) (by exact_mod_cast hol)
    exact ⟨h.1.int_mul j,h.2.int_mul j⟩

end ClosedSimilarity.AxisReturn.Sixfold.Tape
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.position_period_obstruction
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.position_periods_of_rational_seam
