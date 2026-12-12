import SolitonClassification.InflectionPitchWindow

noncomputable section
open Set Filter Topology
namespace ClosedSimilarity.SlowStress

/-- A continuous function on the line with a one-sided Riccati estimate
off its zero set is identically zero. Values at infinity and differentiability
at the zeros are unnecessary. -/
theorem riccati_zero (M : ℝ → ℝ) (cm : Continuous M)
    (h : ∀ s, M s ≠ 0 → ∃ d, HasDerivAt M d s ∧ 3*d ≤ -(M s)^2)
    (t : ℝ) : M t = 0 := by
  by_contra ne
  let R := 7/|M t|
  have rp : 0<R := div_pos (by norm_num) (abs_pos.mpr ne)
  have re : R*|M t|=7 := div_mul_cancel₀ _ (abs_pos.mpr ne).ne'
  let w := fun x:ℝ => R^2-(x-t)^2
  let g := fun x => w x*M x
  have gc : Continuous g := by unfold g w; fun_prop
  have mid : t∈Icc (t-R) (t+R) := ⟨by linarith,by linarith⟩
  obtain ⟨s,hs,top⟩ := isCompact_Icc.exists_isMaxOn ⟨t,mid⟩ (gc.pow 2).continuousOn
  have lb : (7*R)^2≤g s^2 := by
    have eq : g t^2=(7*R)^2 := by
      have ab : |g t|=7*R := by
        simp only [g,w,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
          sub_zero,abs_mul,abs_of_nonneg (sq_nonneg R)]
        linarith only [congrArg (fun z=>z*R) re]
      rw [←sq_abs,ab]
    rw [←eq]
    exact top mid
  have gn : g s≠0 := by
    intro e
    rw [e] at lb
    nlinarith only [lb,sq_pos_of_pos rp]
  have mn : M s≠0 := fun e => gn (by simp [g,e])
  have inside : s∈Ioo (t-R) (t+R) := by
    rcases hs with ⟨hl,hu⟩
    constructor
    · exact hl.lt_of_ne (fun e=>gn (by rw [←e];unfold g w;ring))
    · exact hu.lt_of_ne (fun e=>gn (by rw [e];unfold g w;ring))
  have loc : IsLocalMax (g^2) s := top.isLocalMax (Icc_mem_nhds inside.1 inside.2)
  obtain ⟨d,dm,b⟩ := h s mn
  have dw : HasDerivAt w (-2*(s-t)) s := by
    apply ((((hasDerivAt_id s).sub_const t).pow 2).const_sub (R^2)).congr_deriv
    simp only [id_eq];ring
  have dg : HasDerivAt g ((-2*(s-t))*M s+w s*d) s := dw.mul dm
  have zd := loc.hasDerivAt_eq_zero (dg.pow 2)
  have zero : (-2*(s-t))*M s+w s*d=0 := by
    simp only [Nat.cast_ofNat,Nat.add_one_sub_one,pow_one] at zd
    exact (mul_eq_zero.mp zd).resolve_left (mul_ne_zero (by norm_num) gn)
  have l : -R ≤ s-t := by linarith only [inside.1]
  have u : s-t ≤ R := by linarith only [inside.2]
  have w0 : 0≤w s := by dsimp only [w];nlinarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr l)]
  have key : (g s)^2 ≤ -6*(s-t)*g s := by
    dsimp only [g]
    linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg (w s)),
      congrArg (fun z => w s*z) zero]
  have c : (s-t)^2 ≤ R^2 := sub_nonneg.mp w0
  nlinarith only [key, c, lb, sq_nonneg (g s+6*(s-t)),sq_pos_of_pos rp]

end ClosedSimilarity.SlowStress
#print axioms ClosedSimilarity.SlowStress.riccati_zero
