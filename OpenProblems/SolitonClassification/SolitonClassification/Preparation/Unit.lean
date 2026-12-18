import SolitonClassification.Preparation.Vertical

/-! # Inversion in the coefficient variables -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

theorem tail_zero [Nontrivial V] [CompleteSpace V] (h : 0 < p.radius) (m : ℕ) :
    (tail V p m).sum 0=coeff p m • (1:Op V) := by
  have u := ((tail V p m).hasFPowerSeriesOnBall (tail_radius V h m)).eventually_hasSum.self_of_nhds
  simp only [zero_add,tail,FormalMultilinearSeries.ofScalars_apply_eq] at u
  rw [tail,←u.tsum_eq,tsum_eq_single 0]
  · simp
  · intro i t;rw [zero_pow t,smul_zero]

theorem smul_bijective [CompleteSpace V] {c : ℝ} (b : c≠0) {A : Op V} (h : IsUnit A) :
    IsUnit (c • A) := by
  have u := ContinuousLinearMap.isUnit_iff_bijective.mp h
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  constructor
  · intro x y j;exact u.1 (smul_right_injective V b j)
  · intro z
    obtain ⟨x,e⟩ := u.2 (c⁻¹ • z)
    exact ⟨x,by rw [smul_apply,e,smul_inv_smul₀ b]⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

/-- At a small matrix the analytic tail is invertible, and so is its
selected scalar entry, provided that the input vector is read as one. -/
theorem near_unit [CompleteSpace V] [Nontrivial V] {m : ℕ}
    (e : V) (L : V →L[ℝ] ℝ) (a : L e=1) (h : 0 < p.radius) (k : leading p m) :
    ∀ᶠ M : Op V in 𝓝 0,AnalyticAt ℝ (tail V p m).sum M ∧
      IsUnit ((tail V p m).sum M) ∧ L ((tail V p m).sum M e)≠0 := by
  have q := ((tail V p m).hasFPowerSeriesOnBall (tail_radius V h m)).analyticAt
  have u : IsUnit ((tail V p m).sum 0) := by
    rw [tail_zero h];exact smul_bijective k.2 isUnit_one
  have t : L ((tail V p m).sum 0 e)≠0 := by
    rw [tail_zero h,smul_apply,one_apply_eq_self,map_smul,a,smul_eq_mul,mul_one];exact k.2
  refine q.eventually_analyticAt.and ?_
  refine Filter.Eventually.and (q.continuousAt.eventually (Units.isOpen.mem_nhds u)) ?_
  have w : ContinuousAt (fun M => L ((tail V p m).sum M e)) 0 :=
    L.continuous.continuousAt.comp (q.continuousAt.clm_apply continuousAt_const)
  exact w.eventually_ne t

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {H : E × V → V} {A : Op V}

theorem vertical_derivative (h : AnalyticAt ℝ H 0)
    (d : HasFDerivAt (fun y => H (0,y)) A 0) (u : V) :
    fderiv ℝ H 0 (0,u)=A u := by
  have t := h.differentiableAt.hasFDerivAt
  have k : HasFDerivAt H (fderiv ℝ H 0) (((0:E),(0:V))) := t
  exact DFunLike.congr_fun
    ((k.comp (0:V) (hasFDerivAt_prodMk_right (0:E) (0:V))).unique d) u

theorem normalize (h : AnalyticAt ℝ H 0)
    (d : HasFDerivAt (fun y => H (0,y)) A 0) (a : IsUnit A) :
    ∃ F : E × V → E × V,AnalyticAt ℝ F 0 ∧
      HasFDerivAt F (ContinuousLinearMap.id ℝ (E × V)) 0 ∧
      (∀ x y,F (x,y)=(x,y+
        ((↑a.unit⁻¹ : Op V) (H (x,y)-fderiv ℝ H 0 (x,y))))) ∧
      (∀ x y,H (x,y)=0 ↔ F (x,y)=(x,-((↑a.unit⁻¹ : Op V) (fderiv ℝ H 0 (x,0))))) := by
  let b := (↑a.unit⁻¹ : Op V)
  let D := fderiv ℝ H 0
  let j := (ContinuousLinearMap.inr ℝ E V).comp b
  let F : E × V → E × V := fun z => z+j (H z-D z)
  have form (x : E) (y : V) : F (x,y)=(x,y+b (H (x,y)-D (x,y))) := by
    change (x+0,_)=(x,_)
    rw [add_zero];rfl
  refine ⟨F,analyticAt_id.add ((j.analyticAt _).comp (h.sub (D.analyticAt 0))),?_,form,?_⟩
  · have k := h.differentiableAt.hasFDerivAt
    have l := j.hasFDerivAt.comp (0:E × V) (k.sub D.hasFDerivAt)
    apply ((hasFDerivAt_id (𝕜:=ℝ) (0:E × V)).add l).congr_fderiv
    ext z <;> simp [D]
  · intro x y
    have t : D (x,y)=D (x,0)+A y := by
      rw [←vertical_derivative h d];simpa using map_add D (x,0) (0,y)
    have v (w : V) : b (A w)=w := by
      change ((↑a.unit⁻¹ : Op V)*(↑a.unit : Op V)) w=w
      rw [Units.inv_mul,one_apply_eq_self]
    rw [form]
    rw [Prod.mk.injEq,and_iff_right rfl,t,map_sub,map_add,v]
    have u : Function.Injective b := fun r s e => by
      have q (z : V) : A (b z)=z := by
        change ((↑a.unit : Op V)*(↑a.unit⁻¹ : Op V)) z=z
        rw [Units.mul_inv,one_apply_eq_self]
      exact (q r).symm.trans ((congrArg A e).trans (q s))
    constructor
    · intro r;rw [r,map_zero];abel
    · intro r;apply u;rw [map_zero];calc
        _ = (y + (b (H (x,y)) - (b (D (x,0)) + y)))+b (D (x,0)) := by abel
        _ = _ := by rw [r];abel

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

theorem implicit_vector [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {H : E × V → V} {A : Op V}
    (h : AnalyticAt ℝ H 0) (z : H 0=0)
    (d : HasFDerivAt (fun y => H (0,y)) A 0) (a : IsUnit A) :
    ∃ g : E → V,g 0=0 ∧ AnalyticAt ℝ g 0 ∧
      (∀ᶠ x in 𝓝 0,H (x,g x)=0) ∧ (∀ᶠ y in 𝓝 0,H y=0 → g y.1=y.2) := by
  obtain ⟨F,b,c,u,l⟩ := normalize h d a
  obtain ⟨m,U,W,Z⟩ := Families.invert b c
  let r (x : E) := (x,-((↑a.unit⁻¹ : Op V) (fderiv ℝ H 0 (x,0))))
  have q : r 0=0 := by
    change ((0:E),-((↑a.unit⁻¹ : Op V) (fderiv ℝ H 0 0)))=0
    rw [map_zero,map_zero,neg_zero];rfl
  have y : F 0=0 := ((l 0 0).mp z).trans q
  rw [y] at U Z
  have ar : ContDiff ℝ ω r := by unfold r;fun_prop
  have U' : AnalyticAt ℝ m (r 0) := q.symm ▸ U
  have i : AnalyticAt ℝ (m ∘ r) 0 := U'.comp ar.contDiffAt.analyticAt
  have o : m 0=0 := by simpa only [y] using W.self_of_nhds
  refine ⟨fun x => (m (r x)).2,by dsimp only;rw [q,o];rfl,
    contDiff_snd.contDiffAt.analyticAt.comp i,?_,?_⟩
  · have te : Tendsto r (𝓝 0) (𝓝 0) := q ▸ ar.continuous.tendsto 0
    filter_upwards [te.eventually Z] with x hx
    have k : (m (r x)).1=x := by
      have t := congrArg Prod.fst hx
      change (F ((m (r x)).1,(m (r x)).2)).1=x at t
      rw [u] at t;exact t
    apply (l _ _).mpr
    change F (x,(m (r x)).2)=r x
    conv_lhs => arg 1;arg 1;rw [←k]
    exact hx
  · filter_upwards [W] with w hw j
    have H1 : F w=r w.1 := (l w.1 w.2).mp j
    rw [←H1,hw]

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.tail_zero
#print axioms ClosedSimilarity.Preparation.smul_bijective
#print axioms ClosedSimilarity.Preparation.near_unit
#print axioms ClosedSimilarity.Preparation.normalize
#print axioms ClosedSimilarity.Preparation.implicit_vector
