import SolitonClassification.ZeroAngleVerified
import SolitonClassification.RationalSeamClosure
import SolitonClassification.NearSixfoldFamilies

noncomputable section
open Set Metric SolitonClassification.Rotating
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Sixfold.Tape (variable_seam_return)

private theorem positive_start {u : Triple} (hu : u∈closedBall center radius) : 0 < u 0 := by
  have h := (norm_le_pi_norm (u-center) 0).trans (show ‖u-center‖≤radius by simpa [mem_closedBall,dist_eq_norm] using hu)
  change |u 0-center 0|≤radius at h
  rw [show center 0=1.6548754598234365 by rfl] at h
  norm_num [radius,abs_le] at h
  linarith

theorem curvature_on_reflected_pairs {u : Triple} (hu : u∈closedBall center radius) {δ : ℝ}
    (root : residual δ u=0) (q : ℕ) :
    {s : ℝ | s∈Ico 0 ((q:ℝ)*(2*u 2)) ∧ rotatingK (seed u) s=0}.ncard=2*q ∧
      ∀s∈Ico 0 ((q:ℝ)*(2*u 2)),rotatingK (seed u) s=0 → deriv (rotatingK (seed u)) s≠0 := by
  obtain ⟨t,ht,z,d,unique⟩:=half_inflection hu
  exact ClosedSimilarity.SixfoldSector.reflected_simple_zeros q ht
    (fun s=>congrFun (symmetric_trajectory (u 1) (u 0) s) 0)
    (rotatingTrajectory_coordinate_periodic (variable_seam_return root) 0 (by decide)) z d.ne unique

theorem curvature_periods_of_seam {u : Triple} (hu : u∈closedBall center radius) {δ : ℝ}
    (root : residual δ u=0) (H : ℝ) :
    Function.Periodic (rotatingK (seed u)) H ↔ ∃n : ℤ,H=(n:ℝ)*(2*u 2) := by
  obtain ⟨t,ht,z,d,unique⟩:=half_inflection hu
  exact ClosedSimilarity.CurvaturePeriod.period_iff_integer_pair ht
    (fun s=>congrFun (symmetric_trajectory (u 1) (u 0) s) 0)
    (rotatingTrajectory_coordinate_periodic (variable_seam_return root) 0 (by decide)) z d unique H

private theorem global_tube {u : Triple} (hu : u∈closedBall center radius) {δ : ℝ} (root : residual δ u=0) :
    ∀s,rotatingTrajectory (seed u) s∈outerTube := by
  apply rotatingTrajectory_global_tube (positive_time hu) (variable_seam_return root)
  have pos {s : ℝ} (hs : s∈Icc 0 (u 2)) : rotatingTrajectory (seed u) s∈outerTube := by
    apply outerTube_of_margin (track_tube wide_track hu hs)
    simp
  intro s hs
  by_cases z : 0≤s
  · exact pos ⟨z,hs.2⟩
  · have eq:=symmetric_trajectory (u 1) (u 0) (-s)
    change rotatingTrajectory (seed u) (-(-s))=flip (rotatingTrajectory (seed u) (-s)) at eq
    rw [neg_neg] at eq
    rw [eq]
    simpa [outerTube,flip] using pos (s:=-s) ⟨by linarith,by linarith [hs.1]⟩

private theorem angle_on_lattice {u : Triple} (hu : u∈closedBall center radius) {δ : ℝ}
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
  have ne : P≠0 := (show 0<P by dsimp [P];linarith [positive_time hu]).ne'
  apply (mul_right_inj' ne).mp
  change P*θ ((n:ℝ)*P)=P*((n:ℝ)*d)
  linarith only [eq,show (n:ℝ)*P*d=P*((n:ℝ)*d) by ring]

/-- Any real period of the physical coordinates is a whole number of reflected
pairs. Their net seam rotation is an integer multiple of a full turn. -/
theorem position_period_obstruction {u : Triple} (hu : u∈closedBall center radius) {δ H : ℝ}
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
    apply (mul_right_inj' (neg_ne_zero.mpr (positive_start hu).ne')).mp
    simpa using yy
  obtain ⟨m,ang⟩:=(Real.cos_eq_one_iff _).mp c
  exact ⟨n,m,hn,ang.symm⟩

/-- In lowest terms the geometric period group is exactly the integer multiples
of q reflected pairs. This rules out multiple traversals for the actual position. -/
theorem position_periods_of_rational_seam {u : Triple} (hu : u∈closedBall center radius) {δ : ℝ}
    (root : residual δ u=0) {p : ℤ} {q : ℕ} (cop : p.natAbs.Coprime q)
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
    have ic : IsCoprime (q:ℤ) p := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using cop.symm.gcd_eq_one)
    have dvd : (q:ℤ)∣n := ic.dvd_of_dvd_mul_right ⟨m,eqZ⟩
    obtain ⟨j,ej⟩:=dvd
    refine ⟨j,?_⟩
    rw [hn,ej];push_cast;ring
  · rintro ⟨j,rfl⟩
    have h:=rotating_position_periodic ret q p hol
    exact ⟨h.1.int_mul j,h.2.int_mul j⟩

theorem positive_period_obstruction {u : Triple} (hu : u∈closedBall center radius) {δ H : ℝ}
    (root : residual δ u=0) (hH : 0<H) (px : Function.Periodic (rotatingX (seed u)) H)
    (py : Function.Periodic (rotatingY (seed u)) H) :
    ∃n : ℕ,0<n ∧ ∃m : ℤ,H=(n:ℝ)*(2*u 2) ∧ (n:ℝ)*δ=(m:ℝ)*Real.pi := by
  obtain ⟨n,m,hn,hol⟩:=position_period_obstruction hu root px py
  have h : (0:ℝ)<n := by
    by_contra! le
    have := mul_nonpos_of_nonpos_of_nonneg le (show 0≤2*u 2 by linarith [positive_time hu])
    linarith
  have pos : 0<n := by exact_mod_cast h
  lift n to ℕ using pos.le
  exact ⟨n,by exact_mod_cast pos,m,by simpa using hn,by push_cast at hol;nlinarith⟩

theorem positive_period_iff_rational_seam {u : Triple} (hu : u∈closedBall center radius) {δ : ℝ}
    (root : residual δ u=0) :
    (∃H>0,Function.Periodic (rotatingX (seed u)) H ∧ Function.Periodic (rotatingY (seed u)) H) ↔
      ∃r : ℚ,(r:ℝ)=δ/Real.pi := by
  constructor
  · rintro ⟨H,hH,px,py⟩
    obtain ⟨n,pn,m,_,angle⟩:=positive_period_obstruction hu root hH px py
    refine ⟨(m:ℚ)/n,?_⟩
    push_cast
    apply (div_eq_div_iff (show (n:ℝ)≠0 by exact_mod_cast pn.ne') Real.pi_ne_zero).mpr
    linarith [show δ*(n:ℝ)=(n:ℝ)*δ by ring]
  · rintro ⟨r,eq⟩
    have nz : (r.den:ℝ)≠0 := by exact_mod_cast r.den_nz
    rw [Rat.cast_def] at eq
    have angle := (div_eq_div_iff nz Real.pi_ne_zero).mp eq
    have hol : (r.den:ℝ)*(2*δ)=(r.num:ℝ)*(2*Real.pi) := by nlinarith
    exact ⟨(r.den:ℝ)*(2*u 2),mul_pos (by exact_mod_cast r.den_pos)
      (by linarith [positive_time hu]),rotating_position_periodic (variable_seam_return root) r.den r.num hol⟩

theorem irrational_seam_has_no_positive_period {u : Triple} (hu : u∈closedBall center radius) {δ : ℝ}
    (root : residual δ u=0) (irr : Irrational (δ/Real.pi)) :
    ¬∃H>0,Function.Periodic (rotatingX (seed u)) H ∧ Function.Periodic (rotatingY (seed u)) H := by
  exact fun h => irr ((positive_period_iff_rational_seam hu root).mp h)

end ClosedSimilarity.AxisReturn.ZeroAngle
#print axioms ClosedSimilarity.AxisReturn.ZeroAngle.position_periods_of_rational_seam
#print axioms ClosedSimilarity.AxisReturn.ZeroAngle.positive_period_iff_rational_seam
