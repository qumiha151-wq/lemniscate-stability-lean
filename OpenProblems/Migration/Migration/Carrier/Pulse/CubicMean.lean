import Migration.Carrier.Pulse.ReflectedAngle

/-! # Localized envelopes on the circle and positivity of the slow cubic mean -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Pulse

section
open WaveFlow WaveFlow.Slow Fold

/-- Shape on the first quadrant, with a closed support separated from its boundary. -/
structure Envelope where
  D : ℝ → ℝ
  K : Set ℝ
  compact : IsCompact K
  inside : K ⊆ Ioo 0 (π/2)
  smooth : ContDiff ℝ ∞ D
  range : ∀ q, D q ∈ Icc 0 1
  off : ∀ q, q∉K → D q = 0
  active : ∃ q ∈ K, 0 < D q

namespace Envelope
variable (A : Envelope) {q : ℝ}

theorem localized (c w : ℝ) (p : 0<w) (a : 0<c-w) (b : c+w<π/2) :
    ∃ A : Envelope, A.K = Icc (c-w) (c+w) ∧ A.D c = 1 := by
  let D := fun q : ℝ => Real.smoothTransition (1-((q-c)/w)^2)
  have i : ContDiff ℝ ∞ D := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (((contDiff_id.sub contDiff_const).div_const w).pow 2))
  have e : D c = 1 := by
    simp [D,Real.smoothTransition.one_of_one_le]
  have u (q : ℝ) (h : q∉Icc (c-w) (c+w)) : D q=0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have v : 1≤ |(q-c)/w| := by
      rw [abs_div,abs_of_pos p,le_div_iff₀ p,one_mul,le_abs]
      simp only [mem_Icc,not_and_or,not_le] at h
      rcases h with h|h
      · right; linarith
      · left; linarith
    nlinarith [sq_abs ((q-c)/w)]
  have k : c∈Icc (c-w) (c+w) := ⟨by linarith,by linarith⟩
  refine ⟨⟨D,Icc (c-w) (c+w),isCompact_Icc,?_,i,
    fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,
    u,⟨c,k,by rw [e]; exact zero_lt_one⟩⟩,rfl,e⟩
  exact fun _ h => ⟨a.trans_le h.1,h.2.trans_lt b⟩

theorem exists_envelope : Nonempty Envelope := by
  obtain ⟨A,_⟩ := localized (π/4) (π/8) (by positivity)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  exact ⟨A⟩

def shape (q : ℝ) := side (sin q)*A.D (angle q)
def weight (q : ℝ) := sin q * (A.shape q)^3
def m₀ := Drift.avg (2*π) A.weight

theorem away (h : q∉A.K) : ∀ᶠ y in 𝓝 q, A.D y=0 :=
  (A.compact.isClosed.isOpen_compl.eventually_mem h).mono fun _ i => A.off _ i

theorem away_derivative (h : q∉A.K) : deriv A.D q = 0 :=
  ((hasDerivAt_const q (0:ℝ)).congr_of_eventuallyEq (A.away h)).deriv

theorem absent (h : angle q∉A.K) : ∀ᶠ y in 𝓝 q, angle y ∉ A.K :=
  angle_cont.continuousAt.eventually (A.compact.isClosed.isOpen_compl.eventually_mem h)

theorem shape_smooth : ContDiff ℝ ∞ A.shape := by
  refine contDiff_iff_contDiffAt.mpr fun q => ?_
  by_cases i : angle q ∈ A.K
  · have a := A.inside i
    apply ((contDiffAt_const (c:=side (sin q))).mul
      (A.smooth.contDiffAt.comp q (Fold.smooth a))).congr_of_eventuallyEq
    filter_upwards [side_locally continuous_sin.continuousAt (regular a).1] with y e
    rw [shape,e,Function.comp_apply]
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [A.absent i] with y h
    rw [shape,A.off _ h,mul_zero]

end Envelope

end

/-! ## Parities and a strictly positive cubic mean for every nonzero envelope -/

section
open WaveFlow WaveFlow.Slow Fold
namespace Envelope
variable (A : Envelope) {q : ℝ}

theorem zero_if (s : sin q=0) : A.D (angle q)=0 :=
  A.off _ fun h => (regular (A.inside h)).1 s

theorem zero_near (s : sin q=0) : ∀ᶠ y in 𝓝 q, A.shape y=0 := by
  filter_upwards [A.absent (fun h => (regular (A.inside h)).1 s)] with y h
  rw [shape,A.off _ h,mul_zero]

theorem shape_odd (q : ℝ) : A.shape (-q) = -A.shape q := by
  rw [shape,shape,Fold.even,sin_neg]
  rcases lt_trichotomy (sin q) 0 with h|h|h
  · simp [side,h,not_lt_of_ge (neg_nonneg.mpr h.le)]
  · rw [A.zero_if h]; ring
  · simp [side,h,not_lt_of_ge h.le]

theorem shape_mirror (q : ℝ) : A.shape (π-q) = A.shape q := by
  rw [shape,shape,sin_pi_sub,Fold.mirror]

theorem anti (q : ℝ) : A.shape (q+π) = -A.shape q := by
  rw [show q+π=π-(-q) by ring,A.shape_mirror,A.shape_odd]

theorem periodic : Function.Periodic A.shape (2*π) := by
  intro q
  rw [two_mul,←add_assoc,A.anti,A.anti,neg_neg]

theorem bounded (h : q∈Icc 0 π) : A.shape q ∈ Icc 0 1 := by
  have s := sin_nonneg_of_nonneg_of_le_pi h.1 h.2
  rw [shape,side,if_neg s.not_gt,one_mul]
  exact A.range _

theorem scaled (q : ℝ) : sin q*A.shape q = sin (angle q)*A.D (angle q) := by
  rw [shape,sin_angle,←side_abs,←mul_assoc,mul_comm (sin q)]

theorem weight_eq (q : ℝ) : A.weight q = sin (angle q)*A.D (angle q)^3 := by
  rw [weight,shape,sin_angle,←side_abs,mul_pow,pow_succ (side _) 2,side_sq]
  ring

theorem weight_nonneg (q : ℝ) : 0≤A.weight q := by
  rw [A.weight_eq,sin_angle]
  exact mul_nonneg (abs_nonneg _) (pow_nonneg (A.range _).1 _)

theorem mean_pos : 0<A.m₀ := by
  obtain ⟨q,h,i⟩ := A.active
  have u := A.inside h
  have a : q<π := u.2.trans (by linarith [Real.pi_pos])
  have d : Continuous A.weight := continuous_sin.mul (A.shape_smooth.continuous.pow 3)
  rw [m₀,Drift.avg]
  apply mul_pos (by positivity)
  refine intervalIntegral.integral_pos (by positivity) d.continuousOn
    (fun x _ => A.weight_nonneg x) ⟨q,⟨u.1.le,by linarith [Real.pi_pos]⟩,?_⟩
  rw [A.weight_eq,angle_eq (show q∈Icc 0 (π/2) from ⟨u.1.le,u.2.le⟩)]
  exact mul_pos (sin_pos_of_pos_of_lt_pi u.1 a) (pow_pos i _)

end Envelope

end

end Pulse

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Pulse.Envelope.localized
#print axioms MigrationGeometry.Carrier.Pulse.Envelope.exists_envelope
#print axioms MigrationGeometry.Carrier.Pulse.Envelope.shape_smooth
#print axioms MigrationGeometry.Carrier.Pulse.Envelope.shape_odd
#print axioms MigrationGeometry.Carrier.Pulse.Envelope.periodic
#print axioms MigrationGeometry.Carrier.Pulse.Envelope.bounded
#print axioms MigrationGeometry.Carrier.Pulse.Envelope.mean_pos
