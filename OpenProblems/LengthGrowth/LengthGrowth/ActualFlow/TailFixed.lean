import LengthGrowth.ActualFlow.TailKernel
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section
open Set MeasureTheory Filter Topology
namespace LengthGrowth.RotatingFront.Tail

open BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E]

/-- The ball is in the weighted unknown exp(t/8) x(t). Its negative-time
extension is auxiliary and is made constant by the solution operator. -/
abbrev Path (E : Type*) [NormedAddCommGroup E] :=
  ↥(Metric.closedBall (0 : ℝ →ᵇ E) B)

theorem path_eval (p : Path E) (t : ℝ) : ‖p.val t‖ ≤ B :=
  (p.val.norm_coe_le_norm t).trans (by
    have h := Metric.mem_closedBall.mp p.property
    simpa only [dist_zero_right] using h)

theorem path_dist (p q : Path E) (t : ℝ) :
    ‖p.val t - q.val t‖ ≤ dist p q := by
  rw [Subtype.dist_eq,dist_eq_norm]
  exact (p.val-q.val).norm_coe_le_norm t

variable [NormedSpace ℝ E]

def unpack (p : Path E) (t : ℝ) := Real.exp (-t/8) • p.val t

theorem unpack_cont (p : Path E) : Continuous (unpack p) := by
  unfold unpack
  exact (Real.continuous_exp.comp (continuous_neg.div_const 8)).smul p.val.continuous

theorem unpack_decay (p : Path E) : Decays (unpack p) B := by
  intro t _
  unfold unpack
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,mul_comm]
  exact mul_le_mul_of_nonneg_right (path_eval p t) (Real.exp_pos _).le

theorem unpack_mem (p : Path E) {t : ℝ} (ht : 0 ≤ t) : ‖unpack p t‖ ≤ B :=
  (unpack_decay p t ht).trans (mul_le_of_le_one_right B_pos.le
    (Real.exp_le_one_iff.mpr (by linarith)))

theorem unpack_dist (p q : Path E) : Decays (unpack p - unpack q) (dist p q) := by
  intro t _
  rw [Pi.sub_apply,unpack,unpack,← smul_sub,norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le,mul_comm]
  exact mul_le_mul_of_nonneg_right (path_dist p q t) (Real.exp_pos _).le

def cap (f : ℝ → E) (t : ℝ) := Real.exp (max t 0 / 8) • f (max t 0)

theorem cap_bound {f : ℝ → E} {M : ℝ} (h : Decays f M) (t : ℝ) :
    ‖cap f t‖ ≤ M := by
  unfold cap
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply le_trans (mul_le_mul_of_nonneg_left (h _ (le_max_right t 0)) (Real.exp_pos _).le)
  rw [← mul_assoc,mul_right_comm,← Real.exp_add]
  simp [show max t 0 / 8 + -(max t 0) / 8 = 0 by ring]

def pack (f : ℝ → E) (hf : Continuous f) (hm : Decays f B) : Path E :=
  let cf : C(ℝ,E) := ⟨cap f, by
    have hc : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
    exact (Real.continuous_exp.comp (hc.div_const 8)).smul (hf.comp hc)⟩
  let v := BoundedContinuousFunction.mkOfBound cf (B+B) (fun x y => by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (cap_bound hm x) (cap_bound hm y)))
  ⟨v, Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact BoundedContinuousFunction.norm_le_of_nonempty.mpr (cap_bound hm))⟩

theorem unpack_pack (f : ℝ → E) (hf : Continuous f) (hm : Decays f B)
    {t : ℝ} (ht : 0 ≤ t) : unpack (pack f hf hm) t = f t := by
  change Real.exp (-t/8) • cap f t = f t
  rw [cap,max_eq_left ht,smul_smul,← Real.exp_add,show -t/8+t/8 = 0 by ring,
      Real.exp_zero,one_smul]

theorem pack_dist {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g)
    (hf' : Decays f B) (hg' : Decays g B) {M : ℝ} (h : Decays (f-g) M) :
    dist (pack f hf hf') (pack g hg hg') ≤ M := by
  rw [Subtype.dist_eq,dist_eq_norm]
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro t
  change ‖cap f t - cap g t‖ ≤ M
  simpa only [cap,Pi.sub_apply,smul_sub] using cap_bound h t

variable (g : NonlinearData E)
def source (z : ℝ) (p : Path E) (s : ℝ) := g.g (unpack p s) z

theorem source_cont (z : ℝ) (p : Path E) : Continuous (source g z p) :=
  (g.cont z).comp (unpack_cont p)

theorem source_bound {z : ℝ} (hz : |z| ≤ R) (p : Path E) :
    Decays (source g z p) ((2*B+R)*B) := by
  intro t ht
  apply (g.size _ z (unpack_mem p ht) hz).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (unpack_decay p t ht) (by norm_num [B,R])

theorem source_sub {z w : ℝ} (hz : |z| ≤ R) (hw : |w| ≤ R) (p q : Path E) :
    Decays (source g z p-source g w q) ((5*B+R)*dist p q+B*|z-w|) := by
  intro t ht
  apply (g.lip _ _ z w (unpack_mem p ht) (unpack_mem q ht) hz hw).trans
  rw [add_mul ((5*B+R)*dist p q),mul_assoc (5*B+R),mul_right_comm B]
  exact add_le_add (mul_le_mul_of_nonneg_left (unpack_dist p q t ht) (by norm_num [B,R]))
    (mul_le_mul_of_nonneg_right (unpack_decay q t ht) (abs_nonneg _))

variable [CompleteSpace E] (d : LinearData E)

theorem image_bound {x : E} {z : ℝ} (hx : ‖x‖ ≤ 3*R) (hz : |z| ≤ R) (p : Path E) :
    Decays (d.response x (source g z p)) B := by
  intro t ht
  apply (d.response_bound x (source_cont g z p) (source_bound g hz p) t ht).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  norm_num [B,R] at hx ⊢
  linarith

def step {x : E} {z : ℝ} (hx : ‖x‖ ≤ 3*R) (hz : |z| ≤ R) (p : Path E) : Path E :=
  pack _ (d.response_cont x (source_cont g z p)) (image_bound g d hx hz p)

theorem step_dist {x y : E} {z w : ℝ}
    (hx : ‖x‖ ≤ 3*R) (hy : ‖y‖ ≤ 3*R) (hz : |z| ≤ R) (hw : |w| ≤ R)
    (p q : Path E) :
    dist (step g d hx hz p) (step g d hy hw q) ≤
      400*‖x-y‖+4800*((5*B+R)*dist p q+B*|z-w|) := by
  apply pack_dist
  rw [← d.response_sub x y (source_cont g z p) (source_cont g w q)
    (source_bound g hz p) (source_bound g hw q)]
  exact d.response_bound _ ((source_cont g z p).sub (source_cont g w q))
    (source_sub g hz hw p q)

theorem step_contract {x : E} {z : ℝ} (hx : ‖x‖ ≤ 3*R) (hz : |z| ≤ R) :
    ContractingWith (1/2) (step g d hx hz) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun p q => ?_)⟩
  apply (step_dist g d hx hx hz hz p q).trans
  norm_num [B,R]
  linarith [dist_nonneg (x := p) (y := q)]

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem path_nonempty : Nonempty (Path E) :=
  ⟨⟨0, Metric.mem_closedBall.mpr (by simpa using B_pos.le)⟩⟩

theorem solution_path (x : E) (z : ℝ) (hx : ‖x‖ ≤ 3*R) (hz : |z| ≤ R) :
    ∃ p : Path E, step g d hx hz p = p := by
  let _ : Nonempty (Path E) := path_nonempty
  let _ : CompleteSpace (Path E) := Metric.isClosed_closedBall.completeSpace_coe
  have h := step_contract g d hx hz
  exact ⟨_, h.fixedPoint_isFixedPt⟩

theorem path_stability {x y : E} {z w : ℝ}
    {hx : ‖x‖ ≤ 3*R} {hy : ‖y‖ ≤ 3*R} {hz : |z| ≤ R} {hw : |w| ≤ R}
    {p q : Path E} (hp : step g d hx hz p = p) (hq : step g d hy hw q = q) :
    dist p q ≤ 401*max ‖x-y‖ |z-w| := by
  have h := step_dist g d hx hy hz hw p q
  rw [hp,hq] at h
  norm_num [B,R] at h
  linarith only [h, le_max_left ‖x-y‖ |z-w|, le_max_right ‖x-y‖ |z-w|,
    norm_nonneg (x-y)]

theorem solution_properties {x : E} {z : ℝ}
    {hx : ‖x‖ ≤ 3*R} {hz : |z| ≤ R} {p : Path E}
    (hp : step g d hx hz p = p) :
    d.S (d.corr (source g z p)) = 0 ∧
    ‖d.corr (source g z p)‖ ≤ 13/10^17 ∧
    ∃ h : ℝ → E, h 0 = d.S x + d.corr (source g z p) ∧
       ∀ t, 0 ≤ t → ‖h t‖ ≤ B*Real.exp (-t/8) ∧
         HasDerivAt h (d.A (h t) + g.g (h t) z) t := by
  have hc := source_cont g z p
  have hb := source_bound g hz p
  refine ⟨d.corr_orth hc hb,(d.corr_bound hc hb).trans (by norm_num [R,B]),
    d.response x (source g z p),d.initial _ _,fun t ht => ⟨image_bound g d hx hz p t ht,?_⟩⟩
  have he : unpack p t = d.response x (source g z p) t := by
    calc
      _ = unpack (step g d hx hz p) t := congrArg (fun q => unpack q t) hp.symm
      _ = _ := unpack_pack _ _ _ ht
  apply (d.response_deriv x hc t).congr_deriv
  exact congrArg (fun r => d.A (d.response x (source g z p) t) + g.g r z) he

theorem corr_stability {x y : E} {z w : ℝ}
    {hx : ‖x‖ ≤ 3*R} {hy : ‖y‖ ≤ 3*R} {hz : |z| ≤ R} {hw : |w| ≤ R}
    {p q : Path E} (hp : step g d hx hz p = p) (hq : step g d hy hw q = q) :
    ‖d.corr (source g z p) - d.corr (source g w q)‖ ≤
       (1/1000)*max ‖x-y‖ |z-w| := by
  have hpq := path_stability g d hp hq
  have cp := source_cont g z p
  have cq := source_cont g w q
  rw [← d.corr_sub cp cq (source_bound g hz p) (source_bound g hw q)]
  apply (d.corr_bound (cp.sub cq) (source_sub g hz hw p q)).trans
  norm_num [B,R]
  linarith only [hpq, le_max_left ‖x-y‖ |z-w|, le_max_right ‖x-y‖ |z-w|,
    norm_nonneg (x-y)]

/-- A stable graph with a small Lipschitz correction and strong solutions
on the whole positive half-line, including the derivative at zero. -/
theorem solve (d : LinearData E) (g : NonlinearData E) :
    ∃ c : E → ℝ → E,
      (∀ x z, ‖x‖ ≤ 3*R → |z| ≤ R →
        d.S (c x z) = 0 ∧ ‖c x z‖ ≤ 13/10^17 ∧
        ∃ h : ℝ → E, h 0 = d.S x + c x z ∧
          ∀ t, 0 ≤ t → ‖h t‖ ≤ B*Real.exp (-t/8) ∧
            HasDerivAt h (d.A (h t) + g.g (h t) z) t) ∧
      (∀ x y z w, ‖x‖ ≤ 3*R → ‖y‖ ≤ 3*R → |z| ≤ R → |w| ≤ R →
        ‖c x z-c y w‖ ≤ (1/1000)*max ‖x-y‖ |z-w|) := by
  classical
  let _ : Nonempty (Path E) := path_nonempty
  choose! p hp using solution_path g d
  exact ⟨fun x z => d.corr (source g z (p x z)),
    fun x z hx hz => solution_properties g d (hp x z hx hz),
    fun x y z w hx hy hz hw => corr_stability g d (hp x z hx hz) (hp y w hy hw)⟩

end LengthGrowth.RotatingFront.Tail
#print axioms LengthGrowth.RotatingFront.Tail.solve
