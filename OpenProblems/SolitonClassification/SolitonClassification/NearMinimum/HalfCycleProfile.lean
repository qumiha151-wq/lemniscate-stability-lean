import SolitonClassification.NearMinimum.HalfCycleShooting

/-! # The reflected profiles are primitive and have turning number one -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
namespace Pure
open Ray

namespace Branch

variable {L q c : ℝ} (p : Branch L q c)

theorem length_pos : 0 < p.length := mul_pos (by norm_num) p.half_pos

theorem mirror (s : ℝ) :
    p.z.x.T (p.length-s) = conj (p.z.x.T s) ∧
    p.z.x.X (p.length-s) = -conj (p.z.x.X s) ∧
    p.z.x.S (p.length-s) = conj (p.z.x.S s) :=
  p.z.x.reflect_plane p.velocity p.axis (by rw [p.turn]; simpa using spin_full 1) s

theorem parity (s : ℝ) :
    p.z.x.T (-s) = conj (p.z.x.T s) ∧
    p.z.x.X (-s) = -conj (p.z.x.X s) ∧
    p.z.x.S (-s) = conj (p.z.x.S s) := by
  simpa only [mul_zero,zero_sub] using
    p.z.x.reflect_plane p.z.x.v0 p.z.x.G0 (by rw [p.z.x.θ0,mul_zero,spin_zero]) s

theorem closes (s : ℝ) :
    p.z.x.T (s+p.length) = p.z.x.T s ∧
    p.z.x.X (s+p.length) = p.z.x.X s ∧
    p.z.x.S (s+p.length) = p.z.x.S s := by
  have h := p.mirror (-s)
  simpa only [sub_neg_eq_add,add_comm p.length s,(p.parity s).1,(p.parity s).2.1,
    (p.parity s).2.2,starRingEnd_self_apply,map_neg,neg_neg] using h

theorem support_periods (s : ℝ) :
    p.z.x.k (s+p.length) = p.z.x.k s ∧
    p.z.x.v (s+p.length) = p.z.x.v s ∧
    p.z.x.θ (s+p.length) = p.z.x.θ s+2*π := by
  have y := p.z.x.mirror p.velocity p.axis (-s)
  have j := p.z.x.mirror p.z.x.v0 p.z.x.G0 s
  simp only [mul_zero,zero_sub,p.z.x.θ0] at j
  rw [← length,sub_neg_eq_add,add_comm p.length s] at y
  exact ⟨y.1.trans j.1,y.2.1.trans (by rw [j.2.1,neg_neg]),by
    rw [y.2.2.2.2,p.turn,j.2.2.2.2,sub_neg_eq_add,add_comm]⟩

theorem total_turn : p.z.x.θ p.length = 2*π := by
  simpa [p.z.x.θ0] using (p.support_periods 0).2.2

end Branch

end Pure

end

/-! ## Immersion and pure dilation law -/

section
namespace Pure
open Ray

namespace Branch

variable {L q c : ℝ} (p : Branch L q c)

def curve : ClosedUnitFrenetCurve where
  period := p.length
  period_pos := p.length_pos
  x s := (p.z.x.X s).re
  y s := (p.z.x.X s).im
  tx s := (p.z.x.T s).re
  ty s := (p.z.x.T s).im
  k := p.z.x.k
  v := p.z.x.v
  w := p.z.x.bend
  dx s := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (p.z.x.dX s)
  dy s := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (p.z.x.dX s)
  dtx s := by
    apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (p.z.x.dT s)).congr_deriv
    simp
  dty s := by
    apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (p.z.x.dT s)).congr_deriv
    simp
  dk := p.z.x.dk
  dv := p.z.x.dv
  continuous_w := continuous_iff_continuousAt.mpr (fun t => (p.z.x.dbend t).continuousAt)
  unit s := by
    rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,p.z.x.norm_T,one_pow]
  periodic_x s := congrArg Complex.re (p.closes s).2.1
  periodic_y s := congrArg Complex.im (p.closes s).2.1
  periodic_tx s := congrArg Complex.re (p.closes s).1
  periodic_ty s := congrArg Complex.im (p.closes s).1
  periodic_k s := (p.support_periods s).1
  periodic_v s := (p.support_periods s).2.1

theorem supports (s : ℝ) :
    p.curve.normalSupport s = -p.z.x.F s ∧ p.curve.tangentSupport s = p.z.x.G s := by
  have h := p.curve.unit s
  simp only [ClosedUnitFrenetCurve.normalSupport,ClosedUnitFrenetCurve.tangentSupport,curve,
    Shot.X,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im] at *
  constructor
  · linear_combination -(p.z.x.F s)*h
  · linear_combination (p.z.x.G s)*h

theorem law (s : ℝ) : p.curve.positionForce s = -p.curve.normalSupport s := by
  rw [p.curve.positionForce_eq,(p.supports s).1]
  change p.z.x.F s - p.z.x.k s^3/2 + p.z.x.k s^3/2 = _
  ring

end Branch

end Pure

end

/-! ## Closed profile with turning number one -/

section
namespace Pure
open Ray

namespace Branch

variable {L q c : ℝ} (p : Branch L q c)

theorem varies : ¬∃ k, ∀ s, p.curve.k s = k := by
  rintro ⟨k,e⟩
  have d := p.z.x.dk (p.z.time 0)
  rw [show p.z.x.k = fun _ => k from funext e] at d
  have y := d.unique (hasDerivAt_const _ _)
  have a : 0 < (p.z.x.v (p.z.time 0)/p.z.R^6)/p.z.motion.w 0 := p.z.start_v
  rw [y,zero_div,zero_div] at a
  exact lt_irrefl _ a

theorem maxS : ∃ s, ∀ t, ‖p.z.x.S t‖ ≤ ‖p.z.x.S s‖ :=
  periodic_max p.length_pos
    ((show Continuous p.z.x.S from
      continuous_iff_continuousAt.mpr (fun t => (p.z.x.dS t).continuousAt)).norm)
    (fun t => congrArg norm (p.closes t).2.2)

theorem curve_stress (s : ℝ) : Radius.stress p.curve s = ‖p.z.x.S s‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (p.z.x.S s)),p.z.x.normS]
  rfl

def profile : Profile where
  c := p.curve
  a := 1
  b := 0
  o := p.maxS.choose
  law t := by rw [p.law];ring
  normalized := Or.inr rfl
  varies := p.varies
  peak t := by rw [p.curve_stress,p.curve_stress]; exact p.maxS.choose_spec t

theorem rotation : p.profile.rotation = 2*π := by
  have c : Continuous p.z.x.k := p.z.x.k_smooth.continuous
  change (∫ s in (0:ℝ)..p.length, p.z.x.k s) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => p.z.x.turn s) (c.intervalIntegrable _ _),p.total_turn,p.z.x.θ0,sub_zero]

theorem peak_eq : p.profile.H = ‖p.z.x.S p.profile.o‖ :=
  p.curve_stress _

theorem peak_le (t) : ‖p.z.x.S t‖ ≤ p.profile.H := by
  rw [p.peak_eq]
  exact p.maxS.choose_spec t
end Branch

end Pure

end

/-! ## The constructed length is the least period -/

section
namespace Pure
open Ray

namespace Branch

variable {L q c : ℝ} (p : Branch L q c)

theorem angle_increment {a : ℝ} (j : Function.Periodic p.z.x.X a) :
    p.length * p.z.x.θ a = (2*π)*a := by
  let f (s : ℝ) := p.length*p.z.x.θ s - 2*π*s
  have c : Continuous p.z.x.θ :=
    continuous_iff_continuousAt.mpr (fun t => (p.z.x.turn t).continuousAt)
  have g : Function.Periodic f p.length := by
    intro s
    unfold f
    rw [(p.support_periods s).2.2]
    ring
  obtain ⟨s,m⟩ := periodic_max p.length_pos (by unfold f; fun_prop) g
  have d (t) : f (t+a) = f t + (p.length*p.z.x.θ a - 2*π*a) := by
    unfold f
    rw [(p.z.x.angle_period j).2 t]
    ring
  have i := d (s-a)
  rw [sub_add_cancel] at i
  linarith only [m (s+a),m (s-a),i,d s]

theorem primitive {a : ℝ} (u : 0 < a) (j : Function.Periodic p.z.x.X a) : p.length ≤ a := by
  by_contra! h
  have d := p.angle_increment j
  have k := p.length_pos
  have v : 0 < p.z.x.θ a := pos_of_mul_pos_right (d.symm ▸
    (show 0 < 2*π*a by positivity)) k.le
  have b : p.z.x.θ a < 2*π := by
    apply lt_of_mul_lt_mul_left _ k.le
    linarith only [mul_lt_mul_of_pos_left h (by positivity : 0 < 2*π),d]
  have w := spin_eq_one_near (by linarith [pi_pos] : -(2*π) < p.z.x.θ a)
    b (p.z.x.angle_period j).1
  exact v.ne w.symm

end Branch

end Pure

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.closes
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.parity
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.law
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.rotation
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.primitive
