import LengthGrowth.LongChords.ZeroAngular

/-! # Projection of the force on the entire closed stress range -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T D r z : ℝ} {p : Flow T K M}

open Complex (I)
namespace Angular
open Oscillation.Rotor.Moments Testing Label.ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Cohort ps c}
  {B : ℝ} {A D₀ : Mark → ℝ} {φ ψ : ℝ → ℝ}

def stressField (u₁ : Cohort ps c) (n : ℕ) (t : ℝ) : PairField :=
  (finite (u₁.W first) n t,finite (u₁.W second) n t)

theorem stress_convergence (v₁ : Limit u₁ τ m₁ Y₁ Y₂) : ∃ Z : ℝ → PairField,StronglyMeasurable Z ∧
    ∀ t∈Icc (0:ℝ) 1,Tendsto (fun n => (ps n).alpha t*dist (stressField u₁ n t) (Z t)^2)
      atTop (𝓝 0) := by
  obtain ⟨a,b⟩ := v₁.fields
  refine ⟨fun t => (recovered ps (fieldX m₁ Y₁ Y₂) t,recovered ps (fieldY m₁ Y₁ Y₂) t),a.strong.prodMk b.strong,?_⟩
  intro t i
  have e := a.observe.convergence t
  have f := b.observe.convergence t
  have r := e.add f
  rw [add_zero] at r
  apply squeeze_zero (fun n => mul_nonneg ((ps n).speed_bounds t).1 (sq_nonneg _)) _ r
  intro n
  rw [stressField,Prod.dist_eq]
  simp only [weights,trim_eq i,←mul_add]
  apply mul_le_mul_of_nonneg_left _ ((ps n).speed_bounds t).1
  rcases le_total (dist (finite (u₁.W first) n t)
    (recovered ps (fieldX m₁ Y₁ Y₂) t)) (dist (finite (u₁.W second) n t)
    (recovered ps (fieldY m₁ Y₁ Y₂) t)) with j|j
  · rw [max_eq_right j]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left j]
    exact le_add_of_nonneg_right (sq_nonneg _)

variable {E : ℝ}
theorem stress_test (v₁ : Limit u₁ τ m₁ Y₁ Y₂)
    {L₀ : PairField → ℕ → ℝ → ℝ}
    (a : ∀ n,Integrable (fun t => L₀ (stressField u₁ n t) n t) clockVol)
    (h : ∀ z,WeakZero (L₀ z))
    (b : ∀ n,∀ t∈Icc 0 1,∀ z,|L₀ (stressField u₁ n t) n t-L₀ z n t|≤D)
    (l : ∀ n,∀ t∈Icc 0 1,∀ z,
      (L₀ (stressField u₁ n t) n t-L₀ z n t)^2≤E*(ps n).alpha t)
    (q : ∀ z,∀ ε : ℝ,0<ε → ∃ δ : ℝ,0<δ ∧
      ∀ n,∀ t∈Icc 0 1,∀ x y,dist x z<δ → dist y z<δ → |L₀ x n t-L₀ y n t|<ε) :
    WeakZero (fun n t => L₀ (stressField u₁ n t) n t) := by
  obtain ⟨Z,m,i⟩ := stress_convergence v₁
  apply vary m a h b l q
  intro t r
  simpa only [mul_assoc,mul_zero] using (i t r).const_mul E

end Angular

end

/-! ## Weights in the recovered physical stress -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T D r z : ℝ} {p : Flow T K M}

open Complex (I)
namespace Angular
open Oscillation.Rotor.Moments Testing Label.ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Cohort ps c}
  {B : ℝ} {A D₀ : Mark → ℝ} {φ ψ : ℝ → ℝ}

variable {θ : ℂ → ℝ}
section
variable (u₁ : Cohort ps c)
theorem scalar_read (l : Projection) (n) (i : s∈Icc 0 1) (x) :
    loop (finite (u₁.W l) n s)
      ((path (u₁.smooth n)).forward ((ps n).phys s) x) =
      l.L (forceVector (mark (ps n) ((ps n).phys s) x)) := by
  let t := (ps n).phys s
  let r := curveAt (ps n) t
  have b : ContinuousOn (u₁.W l n s) (Icc 0 1) :=
    (u₁.raw_ct l n).comp (f:=fun x : ℝ => (s,x)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ h => ⟨i,h⟩)
  have p : Periodic (u₁.W l n s) := by
    have a : Function.Periodic (fun x => l.L (stress r.position x)/(k₁ n)^2) r.period := by
      intro y
      dsimp only
      rw [stress_periodic r.smooth r.regular r.periodic y]
    exact (dataAt (ps n) t).density.periodic ((path (u₁.smooth n)).offset t) a
  rw [finite,trim_eq i,loop_exact b p,physical,map_smul]
  let a := path (u₁.smooth n)
  change l.L (stress (curveAt (ps n) t).position (a.index t (a.forward t x)))/(k₁ n)^2 =
    (1/(k₁ n)^2) • l.L (stress (curveAt (ps n) t).position x)
  rw [a.left,smul_eq_mul]
  ring

theorem recover (n) (i : s∈Icc 0 1) (x) :
    unwrap (stressField u₁ n s) ((path (u₁.smooth n)).forward ((ps n).phys s) x) =
      forceVector (mark (ps n) ((ps n).phys s) x) := by
  simp only [unwrap,stressField,scalar_read u₁ first n i,scalar_read u₁ second n i]
  exact Complex.re_add_im _

def pick (u₁ : Cohort ps c) (A : Mark → ℝ) (θ : ℂ → ℝ) (φ : ℝ → ℝ) (Z₀ : PairField) :=
  test u₁ A (weighted θ φ Z₀)

theorem pick_eq (A θ φ) (n) :
    test u₁ (fun z => A z*θ (forceVector z)) φ n =ᵐ[clockVol]
      fun t => pick u₁ A θ φ (stressField u₁ n t) n t := by
  apply (ae_restrict_mem measurableSet_Ioc).mono
  intro t j
  have i : t∈Icc (0:ℝ) 1 := Ioc_subset_Icc_self j
  simp only [pick,test,weighted,recover u₁ n i,mul_assoc]

theorem pick_dist {X Y : PairField} {L : ℝ} (a : Continuous A) (b : Continuous φ) (r : Continuous θ)
    (k : 1≤K) (v : ∀ z∈ForceTest.box 0 M,|A z|≤K)
    (l : 1≤L) (p : ∀ y,|φ y|≤L)
    (j : 0≤B) (w : ∀ y, |θ (unwrap X y)-θ (unwrap Y y)|≤B)
    (n) (i : t∈Icc 0 1) :
    |pick u₁ A θ φ X n t-pick u₁ A θ φ Y n t|≤√((ps n).alpha t)*amp T M*(K*(B*L)) := by
  apply diff_estimate u₁ a a (weighted_ct r b X) (weighted_ct r b Y) (by positivity) _ n i
  intro z h y
  rw [weighted,weighted,←mul_sub,←sub_mul,abs_mul,abs_mul]
  exact mul_le_mul (v z h) (mul_le_mul (w y) (p y) (abs_nonneg _) j)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by linarith)

end
theorem Vanish.weight (v₁ : Limit u₁ τ m₁ Y₁ Y₂) (a : Continuous A)
    (h : Vanish u₁ A) (r : UniformContinuous θ) (d : ∀ z,|θ z|≤1) :
    Vanish u₁ (fun z => A z*θ (forceVector z)) := by
  intro φ b p
  obtain ⟨K,k,v⟩ := mark_bound a 0 M
  obtain ⟨L,l,w⟩ := phi_bound b p
  have f := test_ing u₁ (a.mul (r.continuous.comp force_ct)) b
  have m := normK_pos T M
  have o (n) := pick_eq u₁ A θ φ n
  have g (n) (t) (i : t∈Icc 0 1) (z) :=
    pick_dist u₁ (X:=stressField u₁ n t) (Y:=z) a b r.continuous k v l w
      (show (0:ℝ)≤2 by norm_num) (fun y => (abs_sub _ _).trans
        (by linarith only [d (unwrap (stressField u₁ n t) y),d (unwrap z y)])) n i
  have u : WeakZero (fun n t => pick u₁ A θ φ (stressField u₁ n t) n t) := by
    apply stress_test v₁ (L₀:=pick u₁ A θ φ) (D:=normK T M*(K*(2*L)))
      (E:=(amp T M*(K*(2*L)))^2)
      (fun n => (f n).congr (o n)) (fun z => h _ (weighted_ct r.continuous b z) (weighted_per θ p z))
    · intro n t i z
      exact (g _ _ i z).trans (mul_le_mul_of_nonneg_right (norm_le _ _) (by positivity))
    · intro n t i z
      have y := pow_le_pow_left₀ (abs_nonneg _) (g n t i z) 2
      simp only [sq_abs,mul_pow,Real.sq_sqrt ((ps n).speed_bounds t).1] at y
      exact y.trans (le_of_eq (by ring))
    · intro z ε j
      let η := ε/(normK T M*K*L+1)
      have a₀ : 0<η := by unfold η;positivity
      obtain ⟨δ,j₁,g₁⟩ := Metric.uniformContinuous_iff.mp r η a₀
      refine ⟨δ/12,by positivity,?_⟩
      intro n t i X Y hx hy
      have h₀ (y) : |θ (unwrap X y)-θ (unwrap Y y)|≤η := by
        rw [←Real.dist_eq]
        apply le_of_lt
        apply g₁
        apply (unwrap_dist X Y y).trans_lt
        linarith only [dist_triangle_right X Y z,hx,hy]
      apply (pick_dist u₁ a b r.continuous k v l w a₀.le h₀ n i).trans_lt
      apply (mul_le_mul_of_nonneg_right (norm_le _ _) (by positivity)).trans_lt
      have e : (normK T M*K*L+1)*η=ε := mul_div_cancel₀ _ (by positivity)
      linarith only [e,a₀]
  refine ⟨f,fun s i => (u.sets s i).congr' (Eventually.of_forall fun n => ?_)⟩
  exact integral_congr_ae (ae_restrict_of_ae (o n).symm)

end Angular

end

/-! ## Passage from a stress fibre to all marks -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T D r z : ℝ} {p : Flow T K M}

open Complex (I)
namespace Angular
open Oscillation.Rotor.Moments Testing Label.ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Cohort ps c}
  {B : ℝ} {A D₀ : Mark → ℝ} {φ ψ : ℝ → ℝ}

theorem blend_vanish (v₁ : Limit u₁ τ m₁ Y₁ Y₂)
    (a : Continuous A) (d : Continuous D₀) (i : Vanish u₁ A) (j : Vanish u₁ D₀) (o r) :
    Vanish u₁ (blend A D₀ o r) := by
  have l := cutoff_uc o r
  exact Vanish.add
    (a.mul (l.continuous.comp force_ct))
    (d.mul (continuous_const.sub (l.continuous.comp force_ct)))
    (i.weight v₁ a l (fun v => by
      rw [abs_of_nonneg (cutoff_mem o r v).1]
      exact (cutoff_mem o r v).2))
    (j.weight v₁ d (uniformContinuous_const.sub l) (fun v => by
      rw [abs_of_nonneg (sub_nonneg.mpr (cutoff_mem o r v).2)]
      exact sub_le_self _ (cutoff_mem o r v).1))

theorem glue (v₁ : Limit u₁ τ m₁ Y₁ Y₂) (a : Continuous A)
    (h : ∀ w∈forceVector '' ForceTest.box 0 M,∀ ε : ℝ,0<ε → ∃ D₀ : Mark → ℝ,
      Continuous D₀ ∧ Vanish u₁ D₀ ∧ ∀ z∈ForceTest.box 0 M,forceVector z=w → |A z-D₀ z|<ε) :
    Vanish u₁ A := by
  classical
  apply closure a
  intro ε e
  let F := forceVector '' ForceTest.box 0 M
  choose D₁ d i l using fun w : F => h w w.property ε e
  choose r b q using fun w : F => localize a (d w) (l w)
  let G (w : F) := Metric.ball (w:ℂ) (r w/2)
  have cover : F ⊆ ⋃ w : F,G w :=
    fun w j => mem_iUnion.mpr ⟨⟨w,j⟩,Metric.mem_ball_self (half_pos (b _))⟩
  obtain ⟨s,y⟩ := ((compact 0 M).image force_ct).elim_finite_subcover G
    (fun _ => Metric.isOpen_ball) cover
  have step (t : Finset F) : ∃ D₀ : Mark → ℝ,Continuous D₀ ∧ Vanish u₁ D₀ ∧
      ∀ z∈ForceTest.box 0 M, forceVector z ∈ ⋃ w∈t,G w → |A z-D₀ z|≤ε := by
    induction t using Finset.induction_on with
    | empty => exact ⟨_,continuous_const,zero,fun z _ j => by simp at j⟩
    | @insert w t _ ih =>
      obtain ⟨D₀,g,j,k⟩ := ih
      refine ⟨_,blend_ct (d w) g w (r w),blend_vanish v₁ (d w) g (i w) j w (r w),?_⟩
      intro z p m
      apply blend_bound (b w) (q w z p)
      intro o
      apply k z p
      obtain ⟨u,n,u₁⟩ := mem_iUnion₂.mp m
      refine mem_iUnion₂.mpr ⟨u,?_,u₁⟩
      rcases Finset.mem_insert.mp n with rfl|v
      · exact False.elim (o u₁)
      exact v
  obtain ⟨D₀,d₀,i₀,k⟩ := step s
  exact ⟨D₀,d₀,i₀,fun z j => k z j (y ⟨z,j,rfl⟩)⟩

end Angular

end

/-! ## Angular projection, including the zero-stress fibre -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T D r z : ℝ} {p : Flow T K M}

open Complex (I)
namespace Angular
open Oscillation.Rotor.Moments Testing Label.ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Cohort ps c}
  {B : ℝ} {A D₀ : Mark → ℝ} {φ ψ : ℝ → ℝ}

open Oscillation.Rotor
theorem approx_vanish (u₁ : Cohort ps c) (J η u S f₁ f₂) :
    Vanish u₁ (approx J η u S f₁ f₂) :=
  Vanish.add (continuous_const.mul (symbol_ct _ _)) (continuous_const.mul (symbol_ct _ _))
    ((angular u₁ _ _).mul _) ((angular u₁ _ _).mul _)

theorem defect_zero (J : Projection) {z : Mark}
    (k : ‖ForceTest.axis z‖=1) (h : forceVector z=0) : defect J z=0 := by
  have p := decompose k (x:=z.1^2/2) (w:=z.2.1) h.symm
  have r : z.1^2/2=0 ∧ z.2.1=0 := by
    generalize z.1^2/2=q at p ⊢
    exact ⟨by simpa using (congrArg Complex.re p).symm,by simpa using congrArg Complex.im p⟩
  obtain ⟨a,b⟩ := r
  simp [defect,transfer,a,b,h]

theorem fixed_stress (u₁ : Cohort ps c) (J : Projection) (o : ℂ)
    (_h : o∈forceVector '' ForceTest.box 0 M) (e : 0<ε) :
    ∃ D₀ : Mark → ℝ,Continuous D₀ ∧ Vanish u₁ D₀ ∧
      ∀ z∈ForceTest.box 0 M,forceVector z=o → |defect J z-D₀ z|<ε := by
  let S := ‖o‖
  let η := S⁻¹ • o
  rcases (norm_nonneg o).eq_or_lt with s|s
  · have j : o=0 := norm_eq_zero.mp s.symm
    refine ⟨fun _ => 0,continuous_const,zero,?_⟩
    intro z p a
    rw [defect_zero J p.2.2.1 (a.trans j),sub_zero,abs_zero]
    exact e
  change 0<S at s
  have u : ‖η‖=1 := by
    rw [show η=S⁻¹ • o from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_mul_cancel₀ s.ne'
  have l : ‖I*η‖=1 := by rw [norm_mul,Complex.norm_I,u,one_mul]
  let δ := ε/(2*S+1)
  have d : 0<δ := by unfold δ;positivity
  obtain ⟨f₁,f₂,k⟩ := translation d
  refine ⟨_,approx_ct J η u S f₁ f₂,approx_vanish u₁ _ _ _ _ _ _,?_⟩
  intro z m y
  let x := (z.1^2/2)/S
  let w := z.2.1/S
  have i : S*x=z.1^2/2 := mul_div_cancel₀ _ s.ne'
  have j : S*w=z.2.1 := mul_div_cancel₀ _ s.ne'
  have a : forceVector z=S • η := y.trans (smul_inv_smul₀ s.ne' _).symm
  obtain ⟨b,g,r,t⟩ := fiber_coords m.2.2.1 s u a i j
  obtain ⟨f,h₀⟩ := k x w (by unfold x;positivity) g
  have bound₀ {y : ℂ} {a b : ℝ} (n : ‖y‖=1) (r : |a-b|≤δ) :
      |S*J.L y*(a-b)|≤S*δ := by
    rw [abs_mul,abs_mul,abs_of_pos s]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left ((J.bd y).trans_eq n) s.le).trans_eq
      (mul_one S)) r (abs_nonneg _) s.le
  rw [rotated J r t i j g (by rw [y]),reduce J u s f₁ f₂ b i j g,
    add_sub_add_comm,←mul_sub,←mul_sub]
  apply (abs_add_le _ _).trans_lt
  apply (add_le_add (bound₀ u f) (bound₀ l h₀)).trans_lt
  have j₀ : (2*S+1)*δ=ε := mul_div_cancel₀ _ (by positivity)
  linarith only [j₀,d]

theorem translation_projection (v₁ : Limit u₁ τ m₁ Y₁ Y₂) (J : Projection) :
    Vanish u₁ (defect J) :=
  glue v₁ (defect_ct J) (fun o h _ e => fixed_stress u₁ J o h e)

end Angular

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.stress_test
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.Vanish.weight
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.glue
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.defect_zero
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.translation_projection
