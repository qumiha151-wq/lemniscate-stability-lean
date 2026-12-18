import SolitonClassification.Families.Blocks

/-! # Direction of finite contact at a boundary point -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {h : E → ℝ} {a : E →L[ℝ] ℝ} {x w : E}

theorem graph_at (b : AnalyticAt ℝ h x) (d : HasFDerivAt h a x)
    (z : h x=0) (r : a w=1) :
    ∃ (p : E →L[ℝ] LinearMap.ker a.toLinearMap)
      (g : LinearMap.ker a.toLinearMap → E) (V : Set (LinearMap.ker a.toLinearMap)),
      IsOpen V ∧ AnalyticOnNhd ℝ g V ∧ (∀ y ∈ V,p (g y)=y) ∧
      (∀ᶠ y in 𝓝 x,h y=0 → y∈g '' V) := by
  let K := LinearMap.ker a.toLinearMap
  let p : E →L[ℝ] K := (ContinuousLinearMap.id ℝ E-a.smulRight w).codRestrict K (by
    intro y
    change a (y-a y • w)=0
    rw [map_sub,map_smul,r,smul_eq_mul];ring)
  have e (y : E) : (p y : E)=y-a y • w := rfl
  obtain ⟨f,A,B,C⟩ := slice_inverse b d z r
  let g (y : K) := f y
  have ag : AnalyticAt ℝ g (p x) := A.comp (f:=K.subtypeL) (x:=p x) (K.subtypeL.analyticAt _)
  have j : ∀ᶠ y in 𝓝 (p x),p (g y)=y := by
    have m := (K.subtypeL.continuous.tendsto (p x)).eventually C
    filter_upwards [m] with y hy
    have l : a y=0 := y.2
    apply Subtype.ext
    rw [e];exact hy.2.trans (by change (y:E)-a y • w=y;rw [l,zero_smul,sub_zero])
  obtain ⟨V,t,o,m⟩ := _root_.mem_nhds_iff.mp (ag.eventually_analyticAt.and j)
  refine ⟨p,g,V,o,fun _ i => (t i).1,fun _ i => (t i).2,?_⟩
  filter_upwards [B,p.continuous.continuousAt (o.mem_nhds m)] with y hy i u
  exact ⟨p y,i,hy u⟩

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional differentiation with a fixed direction. -/
def jet (v : E) (f : E → ℝ) : ℕ → E → ℝ
  | 0 => f
  | n+1 => fun x => fderiv ℝ (jet v f n) x v

theorem jet_zero (v : E) (f : E → ℝ) : jet v f 0=f := rfl
theorem jet_next (v : E) (f : E → ℝ) (n : ℕ) (x : E) :
    jet v f (n+1) x=fderiv ℝ (jet v f n) x v := rfl

theorem jet_analytic {x : E} {f : E → ℝ} (b : AnalyticAt ℝ f x) (v : E) (n : ℕ) :
    AnalyticAt ℝ (jet v f n) x := by
  induction n with
  | zero => exact b
  | succ n ih =>
    exact ((ih.fderiv.contDiffAt (n:=ω)).clm_apply
      (contDiffAt_const (c:=v))).analyticAt

theorem jet_along {f : E → ℝ} {c : ℝ → E} {v : E} {W : Set ℝ}
    (d : ∀ t, HasDerivAt c v t) (o : IsOpen W) (a : ∀ t ∈ W,AnalyticAt ℝ f (c t))
    (n : ℕ) : ∀ t∈W, iteratedDeriv n (f ∘ c) t=jet v f n (c t) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero,jet_zero,Function.comp_apply,implies_true]
  | succ n ih =>
    intro t ht
    have e : iteratedDeriv n (f ∘ c) =ᶠ[𝓝 t] jet v f n ∘ c := by
      filter_upwards [o.mem_nhds ht] with y hy using ih y hy
    rw [iteratedDeriv_succ,e.deriv_eq]
    exact (((jet_analytic (a t ht) v n).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (d t)).deriv

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem finite_order {g : ℝ → ℝ} {t : ℝ} (an : AnalyticAt ℝ g t)
    (z : g t=0) (nf : ¬∀ᶠ u in 𝓝 t,g u=0) :
    ∃ n : ℕ,(∀ j<n+1,iteratedDeriv j g t=0) ∧ iteratedDeriv (n+1) g t≠0 := by
  obtain ⟨n,r⟩ := ENat.ne_top_iff_exists.mp (mt analyticOrderAt_eq_top.mp nf)
  have e := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero an).mp r.symm
  cases n with
  | zero => exact (e.2 (by simpa using z)).elim
  | succ n => exact ⟨n,e⟩

theorem line_order {f : E → ℝ} {V : Set E} (a : AnalyticOnNhd ℝ f V)
    (o : IsOpen V) {x v : E} (z : f x=0) (nz : f (x+v)≠0)
    (s : ∀ t ∈ Icc (0:ℝ) 1,x+t • v ∈ V) :
    ∃ n : ℕ,jet v f n x=0 ∧ jet v f (n+1) x≠0 := by
  let c (t : ℝ) := x+t • v
  have c0 : c 0=x := by simp [c]
  have c1 : c 1=x+v := by simp [c]
  have d (t : ℝ) : HasDerivAt c v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have ca : ContDiff ℝ ω c := by unfold c;fun_prop
  have j : AnalyticOnNhd ℝ (f ∘ c) (Icc 0 1) := fun t h =>
    (a (c t) (s t h)).comp ca.contDiffAt.analyticAt
  have t0 : (0:ℝ)∈Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have k : ¬∀ᶠ u in 𝓝 (0:ℝ),(f ∘ c) u=0 := by
    intro h
    have y := j.eqOn_of_preconnected_of_eventuallyEq
      (g:=fun _ => 0) (fun _ _ => analyticAt_const) isPreconnected_Icc t0 h
      (right_mem_Icc.mpr zero_le_one)
    exact nz (by simpa only [Function.comp_apply,c1] using y)
  obtain ⟨n,l,r⟩ := finite_order (j 0 t0) (by simp [c0,z]) k
  have b (m : ℕ) : iteratedDeriv m (f ∘ c) 0=jet v f m x := by
    have q := jet_along d (o.preimage ca.continuous)
      (fun y hy => a (c y) hy) m 0 (s _ t0)
    rwa [c0] at q
  exact ⟨n,by rw [←b];exact l _ (Nat.lt_succ_self _),by rwa [←b]⟩

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s V : Set E} {f : E → ℝ} {x : E}

/-- One fixed dense sequence of directions works at all noninterior zeros. -/
theorem branch {v : ℕ → E} (d : DenseRange v) (a : AnalyticOnNhd ℝ f V)
    (o : IsOpen V) (p : x∈V) (z : f x=0) (bad : ¬∀ᶠ t in 𝓝 x,f t=0) :
    ∃ i n : ℕ,jet (v i) f n x=0 ∧ jet (v i) f (n+1) x≠0 := by
  obtain ⟨r,rp,rb⟩ := Metric.isOpen_iff.mp o x p
  have m : ∃ y ∈ ball x r,f y≠0 := by
    by_contra! h
    exact bad (Filter.mem_of_superset (ball_mem_nhds x rp) h)
  have u : IsOpen {y | y∈ball x r ∧ f y≠0} :=
    open_pull (U:=({0} : Set ℝ)ᶜ) isOpen_ball
      (a.continuousOn.mono rb) isClosed_singleton.isOpen_compl
  obtain ⟨y,h,k⟩ := m
  obtain ⟨_,⟨i,rfl⟩,j,q⟩ := Dense.exists_mem_open (s:=range v) d
    (u.preimage (continuous_const.add continuous_id : Continuous (fun t : E => x+t)))
      ⟨y-x,by simpa [dist_eq_norm] using (show y∈ball x r ∧ f y≠0 from ⟨h,k⟩)⟩
  change x+v i∈ball x r at j
  refine ⟨i,line_order a o z q ?_⟩
  intro t ht
  apply rb
  have b := convex_ball x r (show x ∈ ball x r from mem_ball_self rp)
    j (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rwa [sub_smul,one_smul,smul_add,←add_assoc,sub_add_cancel] at b

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.graph_at
#print axioms ClosedSimilarity.Families.jet_analytic
#print axioms ClosedSimilarity.Families.jet_along
#print axioms ClosedSimilarity.Families.finite_order
#print axioms ClosedSimilarity.Families.line_order
#print axioms ClosedSimilarity.Families.branch
