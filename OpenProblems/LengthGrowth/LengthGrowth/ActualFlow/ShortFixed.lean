import LengthGrowth.ActualFlow.ShortReaction

noncomputable section
open Set MeasureTheory Filter Topology
namespace LengthGrowth.RotatingFront.Short
open Tail

open BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E]

/-- The ball is in the weighted unknown exp(t/5) x(t). Its negative-time
extension is auxiliary and is made constant by the solution operator. -/
abbrev Path (E : Type*) [NormedAddCommGroup E] :=
  ↥(Metric.closedBall (0 : ℝ →ᵇ E) tube)

theorem path_eval (p : Path E) (t : ℝ) : ‖p.val t‖ ≤ tube :=
  (p.val.norm_coe_le_norm t).trans (by
    have h := Metric.mem_closedBall.mp p.property
    simpa only [dist_zero_right] using h)

theorem path_dist (p q : Path E) (t : ℝ) :
    ‖p.val t - q.val t‖ ≤ dist p q := by
  rw [Subtype.dist_eq,dist_eq_norm]
  exact (p.val-q.val).norm_coe_le_norm t

variable [NormedSpace ℝ E]

def unpack (p : Path E) (t : ℝ) := Real.exp (-t/5) • p.val t

theorem unpack_cont (p : Path E) : Continuous (unpack p) := by
  unfold unpack
  exact (Real.continuous_exp.comp (continuous_neg.div_const 5)).smul p.val.continuous

theorem unpack_decay (p : Path E) : Fast (unpack p) tube := by
  intro t _
  unfold unpack
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,mul_comm]
  exact mul_le_mul_of_nonneg_right (path_eval p t) (Real.exp_pos _).le

theorem unpack_mem (p : Path E) {t : ℝ} (ht : 0 ≤ t) : ‖unpack p t‖ ≤ tube :=
  (unpack_decay p t ht).trans (mul_le_of_le_one_right tube_pos.le
    (Real.exp_le_one_iff.mpr (by linarith)))

theorem unpack_dist (p q : Path E) : Fast (unpack p - unpack q) (dist p q) := by
  intro t _
  rw [Pi.sub_apply,unpack,unpack,← smul_sub,norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le,mul_comm]
  exact mul_le_mul_of_nonneg_right (path_dist p q t) (Real.exp_pos _).le

def cap (f : ℝ → E) (t : ℝ) := Real.exp (max t 0 / 5) • f (max t 0)

theorem cap_bound {f : ℝ → E} {M : ℝ} (h : Fast f M) (t : ℝ) :
    ‖cap f t‖ ≤ M := by
  unfold cap
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply le_trans (mul_le_mul_of_nonneg_left (h _ (le_max_right t 0)) (Real.exp_pos _).le)
  rw [← mul_assoc,mul_right_comm,← Real.exp_add]
  simp [show max t 0 / 5 + -(max t 0) / 5 = 0 by ring]

def pack (f : ℝ → E) (hf : Continuous f) (hm : Fast f tube) : Path E :=
  let cf : C(ℝ,E) := ⟨cap f, by
    have hc : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
    exact (Real.continuous_exp.comp (hc.div_const 5)).smul (hf.comp hc)⟩
  let v := BoundedContinuousFunction.mkOfBound cf (tube+tube) (fun x y => by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (cap_bound hm x) (cap_bound hm y)))
  ⟨v, Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact BoundedContinuousFunction.norm_le_of_nonempty.mpr (cap_bound hm))⟩

theorem unpack_pack (f : ℝ → E) (hf : Continuous f) (hm : Fast f tube)
    {t : ℝ} (ht : 0 ≤ t) : unpack (pack f hf hm) t = f t := by
  change Real.exp (-t/5) • cap f t = f t
  rw [cap,max_eq_left ht,smul_smul,← Real.exp_add,show -t/5+t/5 = 0 by ring,
      Real.exp_zero,one_smul]

theorem pack_dist {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g)
    (hf' : Fast f tube) (hg' : Fast g tube) {M : ℝ} (h : Fast (f-g) M) :
    dist (pack f hf hf') (pack g hg hg') ≤ M := by
  rw [Subtype.dist_eq,dist_eq_norm]
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro t
  change ‖cap f t - cap g t‖ ≤ M
  simpa only [cap,Pi.sub_apply,smul_sub] using cap_bound h t

def source (z : ℝ) (p : Path V4) (s : ℝ) := reaction (unpack p s) z

theorem source_cont (z : ℝ) (p : Path V4) : Continuous (source z p) :=
  (polynomial.cont z).comp (unpack_cont p)

theorem source_bound {z : ℝ} (hz : |z| ≤ shot) (p : Path V4) :
    Fast (source z p) ((2*tube+shot)*tube) := by
  intro t ht
  apply (poly_bound _ z (unpack_mem p ht) hz).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (unpack_decay p t ht) (by norm_num [tube,shot])

theorem source_sub {z w : ℝ} (hz : |z| ≤ shot) (hw : |w| ≤ shot) (p q : Path V4) :
    Fast (source z p-source w q) ((5*tube+shot)*dist p q+tube*|z-w|) := by
  intro t ht
  apply (poly_lip _ _ z w (unpack_mem p ht) (unpack_mem q ht) hz hw).trans
  rw [add_mul ((5*tube+shot)*dist p q),mul_assoc (5*tube+shot),mul_right_comm tube]
  exact add_le_add (mul_le_mul_of_nonneg_left (unpack_dist p q t ht) (by norm_num [tube,shot]))
    (mul_le_mul_of_nonneg_right (unpack_decay q t ht) (abs_nonneg _))

variable {d : LinearData V4} (c : Sharp d)
include c

theorem image_bound {x : V4} {z : ℝ} (hx : ‖x‖ ≤ last) (hz : |z| ≤ shot) (p : Path V4) :
    Fast (d.response x (source z p)) tube := by
  intro t ht
  apply (c.response_bound x (source_cont z p) (source_bound hz p) t ht).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  norm_num [tube,shot,last] at hx ⊢
  linarith

def step {x : V4} {z : ℝ} (hx : ‖x‖ ≤ last) (hz : |z| ≤ shot) (p : Path V4) : Path V4 :=
  pack _ (d.response_cont x (source_cont z p)) (image_bound c hx hz p)

theorem step_dist {x y : V4} {z w : ℝ}
    (hx : ‖x‖ ≤ last) (hy : ‖y‖ ≤ last) (hz : |z| ≤ shot) (hw : |w| ≤ shot)
    (p q : Path V4) :
    dist (step c hx hz p) (step c hy hw q) ≤
      3*‖x-y‖+48*((5*tube+shot)*dist p q+tube*|z-w|) := by
  apply pack_dist
  rw [← d.response_sub x y (source_cont z p) (source_cont w q)
    (source_bound hz p).slow (source_bound hw q).slow]
  exact c.response_bound _ ((source_cont z p).sub (source_cont w q))
    (source_sub hz hw p q)

theorem step_contract {x : V4} {z : ℝ} (hx : ‖x‖ ≤ last) (hz : |z| ≤ shot) :
    ContractingWith (1/2) (step c hx hz) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun p q => ?_)⟩
  apply (step_dist c hx hx hz hz p q).trans
  norm_num [tube,shot]
  linarith [dist_nonneg (x := p) (y := q)]

omit c in
theorem path_nonempty : Nonempty (Path V4) :=
  ⟨⟨0, Metric.mem_closedBall.mpr (by simpa using tube_pos.le)⟩⟩

theorem solution_path (x : V4) (z : ℝ) (hx : ‖x‖ ≤ last) (hz : |z| ≤ shot) :
    ∃ p : Path V4, step c hx hz p = p := by
  let _ : Nonempty (Path V4) := path_nonempty
  let _ : CompleteSpace (Path V4) := Metric.isClosed_closedBall.completeSpace_coe
  have h := step_contract c hx hz
  exact ⟨_, h.fixedPoint_isFixedPt⟩


theorem properties {x : V4} {z : ℝ}
    {hx : ‖x‖ ≤ last} {hz : |z| ≤ shot} {p : Path V4}
    (hp : step c hx hz p = p) :
    d.S (d.corr (source z p)) = 0 ∧
    ‖d.corr (source z p)‖ ≤ 35/10^10 ∧
    ∃ h : ℝ → V4, h 0 = d.S x + d.corr (source z p) ∧
       ∀ t, 0 ≤ t → ‖h t‖ ≤ tube*Real.exp (-t/5) ∧
         HasDerivAt h (d.A (h t) + reaction (h t) z) t := by
  have hc := source_cont z p
  have hb := source_bound hz p
  refine ⟨d.corr_orth hc hb.slow,(c.corr_bound hc hb).trans (by norm_num [tube,shot]),
    d.response x (source z p),d.initial _ _,fun t ht => ⟨image_bound c hx hz p t ht,?_⟩⟩
  have he : unpack p t = d.response x (source z p) t := by
    calc
      _ = unpack (step c hx hz p) t := congrArg (fun q => unpack q t) hp.symm
      _ = _ := unpack_pack _ _ _ ht
  apply (d.response_deriv x hc t).congr_deriv
  exact congrArg (fun r => d.A (d.response x (source z p) t) + reaction r z) he

end LengthGrowth.RotatingFront.Short
#print axioms LengthGrowth.RotatingFront.Short.solution_path
#print axioms LengthGrowth.RotatingFront.Short.properties
