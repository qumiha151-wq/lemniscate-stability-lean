import SolitonClassification.ZeroAnglePeriods

/-! Physical primitive expanders of every prescribed nonzero integer turning
number with arbitrarily many simple inflections and arbitrarily large period. -/
noncomputable section
open Set Metric SolitonClassification.Rotating
namespace ClosedSimilarity.AxisReturn.ZeroAngle

/-- The coordinate period group, total turning, actual pure-normal evolution,
and the complete curvature zero set of the initial profile. -/
def primitiveReturn (u : Triple) (p : ℤ) (q : ℕ) : Prop :=
  Sixfold.Tape.physicalReturn u q p ∧
  (∀H : ℝ,(Function.Periodic (rotatingX (seed u)) H ∧ Function.Periodic (rotatingY (seed u)) H) ↔
    ∃j : ℤ,H=(j:ℝ)*((q:ℝ)*(2*u 2))) ∧
  {s : ℝ | s∈Ico 0 ((q:ℝ)*(2*u 2)) ∧ rotatingK (seed u) s=0}.ncard=2*q ∧
  ∀s∈Ico 0 ((q:ℝ)*(2*u 2)),rotatingK (seed u) s=0 → deriv (rotatingK (seed u)) s≠0

theorem primitive_at_fraction {p : ℤ} {q : ℕ} (hq : 0<q) (cop : p.natAbs.Coprime q)
    (near : |(p:ℝ)*Real.pi/q|≤radius) :
    primitiveReturn (branch ⟨(p:ℝ)*Real.pi/q,near⟩) p q := by
  let θ : AngleInterval := ⟨(p:ℝ)*Real.pi/q,near⟩
  let u:=branch θ
  have hu : u∈closedBall center radius := (branch_spec θ).1
  have root : residual θ.val u=0 := (branch_spec θ).2.1
  have hol : (q:ℝ)*(2*θ.val)=(p:ℝ)*(2*Real.pi) := by
    change (q:ℝ)*(2*((p:ℝ)*Real.pi/q))=_
    field_simp
  have ev : 8*rotatingTrajectory (seed u) (u 2) 1=0 := congrFun root 0
  have eq : rotatingTrajectory (seed u) (u 2) 3=0 := congrFun root 1
  have ea : rotatingTrajectory (seed u) (u 2) 5-θ.val=0 := congrFun root 2
  change primitiveReturn u p q
  refine ⟨axis_return_evolution (positive_time hu) hq (fun s hs=>
    outerTube_of_margin (track_tube wide_track hu hs) (by simp [seed]))
    ((mul_eq_zero.mp ev).resolve_left (by norm_num)) eq ?_,
    position_periods_of_rational_seam hu root cop hol,curvature_on_reflected_pairs hu root q⟩
  change (q:ℝ)*(2*rotatingTrajectory (seed u) (u 2) 5)=(p:ℝ)*(2*Real.pi)
  rwa [sub_eq_zero.mp ea]

theorem all_large_denominators {p : ℤ} {q : ℕ} (hq : 0<q) (cop : p.natAbs.Coprime q)
    (large : 262144*p.natAbs≤q) :
    ∃u∈closedBall center radius,residual ((p:ℝ)*Real.pi/q) u=0 ∧ primitiveReturn u p q := by
  have qr : 0<(q:ℝ) := by exact_mod_cast hq
  have ar : 262144*(p.natAbs:ℝ)≤(q:ℝ) := by exact_mod_cast large
  have ab : |(p:ℝ)|=(p.natAbs:ℝ) := by
    cases p with
    | ofNat n => simp
    | negSucc n =>
      simp
      rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) n])]
      ring
  have near : |(p:ℝ)*Real.pi/q|≤radius := by
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos qr,ab,div_le_iff₀ qr,radius]
    have b:=mul_le_mul_of_nonneg_left Real.pi_lt_four.le (show 0≤(p.natAbs:ℝ) by positivity)
    linarith
  exact ⟨branch ⟨_,near⟩,(branch_spec _).1,(branch_spec _).2.1,primitive_at_fraction hq cop near⟩

/-- Keeping the signed tangent winding fixed while q grows forces geometrically
distinct primitive profiles by their different numbers of simple inflections. -/
theorem fixed_winding_unbounded (p : ℤ) (hp : p≠0) (N : ℕ) :
    ∃q>N,∃u∈closedBall center radius, primitiveReturn u p q ∧ (N:ℝ)<(q:ℝ)*(2*u 2) := by
  let q:=(262144+N)*p.natAbs+1
  have ap : 1≤p.natAbs := Int.natAbs_pos.mpr hp
  have large : 262144*p.natAbs≤q := by dsimp [q];rw [Nat.add_mul];omega
  have nlt : N<q := by
    have cmp:=Nat.mul_le_mul_left N ap
    dsimp [q];rw [Nat.add_mul];omega
  have cop : p.natAbs.Coprime q :=
    (Nat.coprime_mul_right_add_right p.natAbs 1 (262144+N)).mpr (Nat.coprime_one_right _)
  obtain ⟨u,hu,_,pr⟩:=all_large_denominators (Nat.zero_lt_of_lt nlt) cop large
  refine ⟨q,nlt,u,hu,pr,?_⟩
  have e:=(norm_le_pi_norm (u-center) 2).trans (show ‖u-center‖≤radius by simpa [mem_closedBall,dist_eq_norm] using hu)
  change |u 2-center 2|≤radius at e
  rw [show center 2=4.3391787008426892 by rfl] at e
  norm_num [abs_le,radius] at e
  have en : (N:ℝ)<q := by exact_mod_cast nlt
  exact en.trans_le (le_mul_of_one_le_right (by positivity) (by linarith))

#print axioms primitive_at_fraction
#print axioms all_large_denominators
#print axioms fixed_winding_unbounded
end ClosedSimilarity.AxisReturn.ZeroAngle
