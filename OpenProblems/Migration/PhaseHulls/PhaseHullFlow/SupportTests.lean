import PhaseHullFlow.ShortSlab

/-! # Reading the weighted tests on a limiting position -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

namespace Detector

def axis (h : A^2+B^2=1) : Projection where
  L := A • Complex.reCLM + B • Complex.imCLM
  bd := by
    intro x
    have m := unit_dot h x.re x.im
    change |dot A B x.re x.im| ≤ ‖x‖
    apply le_of_sq_le_sq _ (_root_.norm_nonneg _)
    rw [sq_abs,Complex.sq_norm,Complex.normSq_apply,←sq,←sq]
    exact m

theorem axis_value (p : Flow T K M) (h : A^2+B^2=1) (t x : ℝ) :
    Geometry.point p (axis h) t x=dot A B (Geometry.point p first t x)
      (Geometry.point p second t x) := by
  let y := (curveAt p t).position x
  let z := p.shape.position 0 0
  change (dot A B y.re y.im-dot A B z.re z.im)/K=dot A B ((y.re-z.re)/K) ((y.im-z.im)/K)
  unfold dot
  ring

theorem point_read (a : SmoothStart p) (J : Projection) (i : s∈Icc 0 1) :
    curve p (positionExt a J) s=
      (dataAt p (p.phys s)).density.pull ((path a).offset (p.phys s)) (Geometry.point p J (p.phys s)) := by
  change positionExt a J (p.phys s)=_
  rw [positionExt,(continued (evolution a J)).2 _ (p.within i).1]
  rfl

theorem axis_read (a : SmoothStart p) (h : A^2+B^2=1) (i : s∈Icc 0 1) (x) :
    curve p (positionExt a (axis h)) s x=
      dot A B (curve p (positionExt a first) s x) (curve p (positionExt a second) s x) := by
  rw [point_read a _ i,point_read a _ i,point_read a _ i]
  exact axis_value _ _ _ _

theorem curve_range (a : SmoothStart p) (J : Projection) (i : s∈Icc 0 1) :
    range (Geometry.point p J (p.phys s))=curve p (positionExt a J) s '' Icc 0 1 := by
  rw [point_read a _ i]
  let D := (dataAt p (p.phys s)).density
  let f := Geometry.point p J (p.phys s)
  let v := (path a).offset (p.phys s)
  have u : Function.Periodic (D.pull v f) 1 := D.periodic v (lane p J (p.phys s)).bx
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    let y := D.code x+v
    refine ⟨Int.fract y,rem_mem y,?_⟩
    have l : D.pull v f (Int.fract y)=D.pull v f y := by
      simpa only [Int.fract,zsmul_eq_mul,mul_one] using u.sub_zsmul_eq (x:=y) ⌊y⌋
    exact l.trans (congrArg f (D.left v x))
  rintro _ ⟨x,_,rfl⟩
  exact ⟨D.param v x,rfl⟩
end Detector

end

/-! ## Reading the energy test in the bending coordinate -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

namespace Detector

theorem area_read (a : SmoothStart p) (J : Projection) (i : s∈Icc 0 1) (j : Continuous F) :
    valueE p J F (p.phys s)=p.mass s*total (fun x => F (curve p (positionExt a J) s x)) := by
  let S := dataAt p (p.phys s)
  let e := lane p J (p.phys s)
  let f := fun x => F (e.X x)
  let u := (path a).offset (p.phys s)
  have h : Function.Periodic f p.shape.period := fun x => congrArg F (e.bx x)
  have r := S.density.pulled u (show Continuous f from j.comp (cx e)) h
  have m : p.mass s=S.density.mass := (regularized p (p.within i).1).symm
  rw [m,point_read a J i]
  change line S (fun x => f x*S.mu x) = S.density.mass*total (S.density.pull u f)
  rw [r,mul_div_cancel₀ _ S.density.mp.ne']
  apply intervalIntegral.integral_congr
  intro x _
  change S.ρ x*(f x*S.mu x)=f x*(S.ρ x*S.mu x)
  ring

theorem read_cont (a : SmoothStart p) (J : Projection) (i : s∈Icc 0 1) :
    Continuous (curve p (positionExt a J) s) := by
  rw [point_read a J i]
  exact (cx (lane p J (p.phys s))).comp ((dataAt p (p.phys s)).density.cp _)

theorem mark_zero (a : SmoothStart p) (J : Projection) (i : s∈Icc 0 1)
    (c : ℝ) (q : ∀ x∈Icc 0 1,F (curve p (positionExt a J) s x)=0) :
    valueJ c p J F (p.phys s)=0 := by
  have l (x) : F (Geometry.point p J (p.phys s) x)=0 := by
    obtain ⟨y,w,r⟩ := (curve_range a J i).subset (mem_range_self x)
    exact (congrArg F r).symm.trans (q y w)
  unfold Geometry.point at l
  simp only [valueJ,markTest,line,l,zero_mul,mul_zero,intervalIntegral.integral_zero]
end Detector

end

/-! ## Uniform convergence of directed projections on the full clock -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

namespace Detector

def screen (X Y : ℝ → ℝ → ℝ) (A B : ℝ) := projected A B (lift X) (lift Y)
def projectionAt (u₁ : Batch ps c C) (J : Projection) n := curve (ps n) (u₁.pos J n)
def unitSquare := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1


variable (prof : Profile u₁ P τ m₁ X Y) (dir : A^2+B^2=1)

include prof dir

omit dir in
theorem screen_ct : Continuous (Function.uncurry (screen X Y A B)) :=
  (continuous_const.mul (joint prof.one)).add (continuous_const.mul (joint prof.two))

theorem screen_uniform : TendstoUniformlyOn
    (fun n => Function.uncurry (projectionAt u₁ (axis dir) n))
    (Function.uncurry (screen X Y A B)) atTop unitSquare := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε h
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp prof.one.2.1 _ (half_pos h),
    Metric.tendstoUniformlyOn_iff.mp prof.two.2.1 _ (half_pos h)] with n l r
  rintro ⟨s,x⟩ ⟨i,j⟩
  have a : (s,x)∈Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 3 := ⟨i,window3 j⟩
  specialize l _ a
  specialize r _ a
  simp only [Function.uncurry,Real.dist_eq] at l r ⊢
  unfold projectionAt screen projected along Batch.pos at *
  rw [axis_read (u₁.smooth n) dir i,lift_eq prof.one i (window3 j),lift_eq prof.two i (window3 j)]
  have u (a b x y : ℝ) : dot A B a b-dot A B x y=dot A B (a-x) (b-y) := by unfold dot;ring
  rw [u]
  exact lt_of_le_of_lt (unit_mod dir _ _) (by linarith only [l,r])

theorem bounded_screen :
    ∃ d,∀ᶠ n in atTop,∀ t∈Icc 0 T,∀ x,|Geometry.point (ps n) (axis dir) t x|≤d := by
  obtain ⟨v,m⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((screen_ct (A:=A) (B:=B) prof).continuousOn (s:=unitSquare))
  refine ⟨v+1,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (screen_uniform prof dir) 1 zero_lt_one]
    with n k t i x
  have y := (ps n).range i
  rw [←(ps n).left i]
  obtain ⟨z,w,l⟩ := (curve_range (u₁.smooth n) (axis dir) y).subset (mem_range_self x)
  rw [←l]
  have b : ((ps n).time t,z)∈unitSquare := ⟨y,w⟩
  have q := k _ b
  have h := m _ b
  simp only [Function.uncurry,Real.dist_eq,projectionAt,Batch.pos,Real.norm_eq_abs] at q h
  rw [abs_le]
  constructor <;> linarith only [(abs_lt.mp q).1,(abs_lt.mp q).2,(abs_le.mp h).1,(abs_le.mp h).2]
end Detector

end

/-! ## Detecting a strict separation from a limiting support value -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

namespace Detector

def window (k : ℝ) := fun x => Real.smoothTransition (x-k)

theorem window_smooth (k : ℝ) : ContDiff ℝ ∞ (window k) :=
  (Real.smoothTransition.contDiff (n:=⊤)).comp (contDiff_id.sub contDiff_const)

theorem window_zero (i : x≤k) : window k x=0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr i)

def visible (m₁ : ℝ → ℝ) (X Y : ℝ → ℝ → ℝ) (A B k s : ℝ) :=
  m₁ s * total (fun x => window k (screen X Y A B s x))


variable (prof : Profile u₁ P τ m₁ X Y) (dir : A^2+B^2=1)

include prof

theorem visible_ct (A B k : ℝ) :
    ContinuousOn (visible m₁ X Y A B k) (Icc 0 1) := by
  have z := prof.clock.ac.continuousOn
  rw [uIcc_of_le zero_le_one] at z
  exact z.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun t x => window k (screen X Y A B t x))
    ((window_smooth k).continuous.comp (screen_ct prof)) continuous_const).continuousOn

theorem seen (i : s∈Icc 0 1) (q : k<supportAt X Y A B s) :
    0<visible m₁ X Y A B k s := by
  have u : Continuous (screen X Y A B s) :=
    (screen_ct prof).comp (continuous_const.prodMk continuous_id)
  obtain ⟨x,y,w,_⟩ := peak_max zero_lt_one u.continuousOn
  have z : 0<Geometry.bound c M := zero_lt_one.trans_le
    (((u₁.annulus 0).bounds (u₁.small 0) ((ps 0).within i)).large)
  apply mul_pos ((one_div_pos.mpr z).trans_le (prof.positive_mass i))
  exact intervalIntegral.integral_pos zero_lt_one ((window_smooth k).continuous.comp u).continuousOn
    (fun _ _ => Real.smoothTransition.nonneg _)
    ⟨x,y,Real.smoothTransition.pos_of_pos (sub_pos.mpr (q.trans_eq w.symm))⟩

theorem hidden (q : supportAt X Y A B s≤k) :
    visible m₁ X Y A B k s=0 := by
  have u : Continuous (screen X Y A B s) :=
    (screen_ct prof).comp (continuous_const.prodMk continuous_id)
  obtain ⟨_,_,_,w⟩ := peak_max zero_lt_one u.continuousOn
  have h : total (fun x => window k (screen X Y A B s x))=∫ _ in (0:ℝ)..1,(0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun x r => window_zero ((w x r).trans q)
  rw [visible,h,intervalIntegral.integral_zero,mul_zero]
end Detector

end

/-! ## Limits of the material integrals at fixed clock values -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

namespace Detector

def onE (ps : ∀ n,Flow T (k₁ n) M) (J : Projection) (k s : ℝ) (n : ℕ) :=
  valueE (ps n) J (window k) ((ps n).phys s)
def onJ (ps : ∀ n,Flow T (k₁ n) M) (c : ℝ) (J : Projection) (k s : ℝ) (n : ℕ) :=
  valueJ c (ps n) J (window k) ((ps n).phys s)
def paid (ps : ∀ n,Flow T (k₁ n) M) (s : ℝ) (n : ℕ) :=
  scale (k₁ n)*spend (dataAt (ps n) ((ps n).phys s))


variable (prof : Profile u₁ P τ m₁ X Y) (dir : A^2+B^2=1)

include prof dir

theorem read_limit (i : s∈Icc 0 1) (k : ℝ) :
    Tendsto (onE ps (axis dir) k s) atTop (𝓝 (visible m₁ X Y A B k s)) := by
  let g := fun n x => window k (projectionAt u₁ (axis dir) n s x)
  have l := (window_smooth k).continuous
  have v : Tendsto (fun n => total (g n)) atTop
      (𝓝 (total (fun x => window k (screen X Y A B s x)))) := by
    have meas : ∀ᶠ n in atTop, AEStronglyMeasurable (g n) (volume.restrict (uIoc 0 1)) :=
      Eventually.of_forall fun n =>
        (l.comp (read_cont (u₁.smooth n) (axis dir) i)).aestronglyMeasurable
    have bd : ∀ᶠ n in atTop, ∀ᵐ x : ℝ, x∈uIoc (0:ℝ) 1 → ‖g n x‖≤1 :=
      Eventually.of_forall fun n => Eventually.of_forall fun x _ => by
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤g n x from Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (1:ℝ)) meas bd intervalIntegrable_const ?_
    filter_upwards with x u
    have b : (s,x)∈unitSquare := ⟨i,by simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc u⟩
    have ho := (screen_uniform prof dir).tendsto_at (x:=(s,x)) b
    simp only [Function.uncurry] at ho
    exact (l.tendsto (screen X Y A B s x)).comp ho
  apply (((prof.clock.masses u₁.high).tendsto_at i).mul v).congr'
  exact Eventually.of_forall fun n => (area_read (u₁.smooth n) (axis dir) i l).symm

theorem branch_absent (i : s∈Icc 0 1) (z : supportAt X Y A B s<k) :
    ∀ᶠ n in atTop,onJ ps c (axis dir) k s n=0 := by
  have u : Continuous (screen X Y A B s) :=
    (screen_ct prof).comp (continuous_const.prodMk continuous_id)
  obtain ⟨_,_,_,w⟩ := peak_max zero_lt_one u.continuousOn
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (screen_uniform prof dir) _
    (sub_pos.mpr z)] with n h
  apply mark_zero (u₁.smooth n) _ i
  intro x y
  have l : dist (screen X Y A B s x) (curve (ps n) (positionExt (u₁.smooth n) (axis dir)) s x)
      < k-supportAt X Y A B s := h (s,x) ⟨i,y⟩
  have p : screen X Y A B s x≤supportAt X Y A B s := w x y
  rw [Real.dist_eq] at l
  exact window_zero (by linarith only [(abs_lt.mp l).1,p])
end Detector

end

/-! ## Uniformity in the approximating sequence -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

namespace Detector

variable (prof : Profile u₁ P τ m₁ X Y) (dir : A^2+B^2=1)

include prof dir

theorem valid (k : ℝ) :
    ∃ d L, ∀ᶠ n in atTop,Inputs (ps n) c d L (axis dir) (window k) := by
  obtain ⟨d,h⟩ := bounded_screen prof dir
  obtain ⟨L,l⟩ := make_cap (window_smooth k) (baseK c M) d c
  refine ⟨d,L,?_⟩
  filter_upwards [h] with n y
  exact ⟨u₁.smooth n,u₁.annulus n,u₁.small n,y,window_smooth k,
    fun x => Real.smoothTransition.nonneg _,l⟩

omit dir in
theorem delayed (i : s∈Icc 0 1) (j : t∈Icc 0 1) (L r : ℝ) :
    Tendsto (fun n => delay (baseK c M) M L (scale (k₁ n)) r ((ps n).phys t-(ps n).phys s))
      atTop (𝓝 (delay (baseK c M) M L 0 r (τ t-τ s))) := by
  have y := (prof.clock.physical.tendsto_at j).sub (prof.clock.physical.tendsto_at i)
  exact ((y.const_mul (r*baseK c M)).add
    ((tendsto_const_nhds.add u₁.little).mul_const (M^2))).const_mul L
end Detector

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Detector.axis_read
#print axioms MigrationGeometry.PhaseHulls.Detector.curve_range
#print axioms MigrationGeometry.PhaseHulls.Detector.area_read
#print axioms MigrationGeometry.PhaseHulls.Detector.mark_zero
#print axioms MigrationGeometry.PhaseHulls.Detector.screen_uniform
#print axioms MigrationGeometry.PhaseHulls.Detector.bounded_screen
#print axioms MigrationGeometry.PhaseHulls.Detector.visible_ct
#print axioms MigrationGeometry.PhaseHulls.Detector.seen
#print axioms MigrationGeometry.PhaseHulls.Detector.hidden
#print axioms MigrationGeometry.PhaseHulls.Detector.read_limit
#print axioms MigrationGeometry.PhaseHulls.Detector.branch_absent
#print axioms MigrationGeometry.PhaseHulls.Detector.valid
#print axioms MigrationGeometry.PhaseHulls.Detector.delayed
