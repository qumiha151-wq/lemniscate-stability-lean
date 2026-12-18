import SolitonClassification.Moduli.Integral

/-! # The sharp bound and its circular equality case -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {M : ℝ} {p : Signature} {S : Set Signature}

theorem action_analytic : ContDiff ℝ ω action := by
  let f := fun z : Signature × ℝ => (route z.1 z.2 .k)^2
  have h : ContDiff ℝ ω f := ((contDiff_apply _ _ _).comp route_analytic).pow _
  exact (contDiff_apply _ _ _).mul ((analytic_integral h 0).comp
    (contDiff_id.prodMk (contDiff_apply _ _ _)))

theorem length_estimate_returns (h : p∈returns) : p 0 ≤ action p + 1 := by
  have i : (1:ℝ)≤Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  nlinarith [action_lower_returns h,mul_le_mul_of_nonneg_right i (sq_nonneg (p 0))]

theorem length_estimate (h : Canonical p) : p 0 ≤ action p + 1 :=
  length_estimate_returns ⟨h.1,h.2.1⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

variable {m : Marked} {p : Signature}

theorem defect_vanish (a : m.Anchored)
    (e : action m.signature=Real.sqrt 2*(m.signature 0)^2) :
    ∀ s,m.across s= -Real.sqrt 2*m.curve.k s/2 := by
  rw [action,from_anchor a] at e
  change m.curve.period * (∫ s in (0:ℝ)..m.curve.period,m.curve.k s^2) =
    Real.sqrt 2*m.curve.period^2 at e
  have b : (∫ s in (0:ℝ)..m.curve.period,m.curve.k s^2)=m.curve.period*Real.sqrt 2 :=
    mul_left_cancel₀ m.curve.period_pos.ne' (e.trans (by ring))
  let f (s : ℝ) := (m.across s+Real.sqrt 2*m.curve.k s/2)^2
  have per : Function.Periodic f m.curve.period := by
    intro t
    simp only [f,m.across_period t,m.curve.periodic_k t]
  have c : Continuous f :=
    (m.across_cont.fun_add ((m.curve.continuous_k.const_mul _).div_const _)).fun_pow 2
  have z : (∫ s in (0:ℝ)..m.curve.period,f s)=0 :=
    (action_defect a).symm.trans (sub_eq_zero.mpr b)
  have k := continuous_nonneg_zero_of_integral_zero m.curve.period_pos c
    (fun _ _ => sq_nonneg _) z
  intro s
  obtain ⟨t,j,i⟩ := per.exists_mem_Ico₀ m.curve.period_pos s
  have w : (m.across s+Real.sqrt 2*m.curve.k s/2)^2=0 := i.trans (k t ⟨j.1,j.2.le⟩)
  linarith only [sq_eq_zero_iff.mp w]

/-- Vanishing of the defect makes the work constant. Its expression
in the moving frame then reduces to a multiple of the tangential component. -/
theorem work_product (a : m.Anchored)
    (e : ∀ s,m.across s= -Real.sqrt 2*m.curve.k s/2) :
    ∀ s t,m.curve.k s^2*m.along s=m.curve.k t^2*m.along t := by
  have d (s : ℝ) : deriv m.work s=0 := by
    rw [(Marked.work_rate a s).deriv,e s]
    linear_combination -(m.curve.k s^2/4) * Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have q (s : ℝ) : m.work s= -(m.curve.k s^2*m.along s)/2 := by
    have g := m.across_rate s
    rw [show m.across=(fun u => -Real.sqrt 2*m.curve.k u/2) from funext e] at g
    have b := g.unique (((m.curve.dk s).const_mul (-Real.sqrt 2)).div_const 2)
    rw [Marked.work,e s]
    linear_combination -(m.curve.k s)*b
  intro s t
  have i := is_const_of_deriv_eq_zero
    (show Differentiable ℝ m.work from fun u => (Marked.work_rate a u).differentiableAt) d s t
  rw [q s,q t] at i
  linarith only [i]

theorem work_rigid (a : m.Anchored)
    (e : ∀ s,m.across s= -Real.sqrt 2*m.curve.k s/2) : m.FlatBend := by
  by_contra n
  obtain ⟨t,z⟩ := Marked.bend_zero n
  have w (s : ℝ) : m.curve.k s^2*m.along s=0 := by
    rw [work_product a e s t,z]
    ring
  let f (u : ℝ) := m.along u*m.along u
  have per : Function.Periodic f m.curve.period := by
    intro u
    simp only [f,m.along_period u]
  obtain ⟨s,b⟩ := cycle_top m.curve.period_pos per (m.along_cont.fun_mul m.along_cont)
  have d := (show IsLocalMax f s from Eventually.of_forall b).hasDerivAt_eq_zero
    ((m.along_rate s).mul (m.along_rate s))
  have x : m.along s=0 := by
    by_contra k
    have j := sq_eq_zero_iff.mp ((mul_eq_zero.mp (w s)).resolve_right k)
    rw [a.scale,j] at d
    exact k (by linarith only [d])
  have u : m.along=(fun _ => 0) := by
    funext r
    have i := b r
    simp only [f,x,mul_zero] at i
    exact sq_eq_zero_iff.mp (le_antisymm (by rwa [sq]) (sq_nonneg _))
  have v := (m.along_rate t).deriv
  rw [u,deriv_const,a.scale,z,zero_mul,add_zero] at v
  exact zero_ne_one v

/-- Equality in the length bound singles out the circular stratum. -/
theorem action_eq_iff (h : Canonical p) :
    action p=Real.sqrt 2*(p 0)^2 ↔ equilibrium p := by
  obtain ⟨m,a,rfl⟩ := realizes h.1 h.2.1
  refine ⟨fun e => (equilibrium_iff a).mpr (work_rigid a (defect_vanish a e)),?_⟩
  intro z
  have u : m.curve.k=(fun _ => m.curve.k 0) := funext ((equilibrium_iff a).mp z)
  have c : m.curve.k 0 ^ 4=2 := z.2.2
  have k := congrArg Real.sqrt c
  rw [show 4=2*2 by rfl,pow_mul,Real.sqrt_sq (sq_nonneg _)] at k
  rw [action,from_anchor a]
  change m.curve.period * (∫ s in (0:ℝ)..m.curve.period,m.curve.k s^2) =
    Real.sqrt 2*m.curve.period^2
  rw [u,intervalIntegral.integral_const,smul_eq_mul,sub_zero,k]
  ring

theorem action_strict (h : Canonical p) (n : ¬equilibrium p) :
    Real.sqrt 2*(p 0)^2 < action p :=
  lt_of_le_of_ne (action_lower h) (fun e => n ((action_eq_iff h).mp e.symm))

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.action_analytic
#print axioms ClosedSimilarity.Preparation.length_estimate
#print axioms ClosedSimilarity.Preparation.action_eq_iff
#print axioms ClosedSimilarity.Preparation.action_strict
