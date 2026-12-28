import LengthGrowth.LongChords.ZeroFrame

/-! # The physical sequence with a bending mass bound -/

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

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}

/-- The two material bounds used in the coordinate change. -/
structure Size (a₀ : Sample P ε) (K : ℝ) : Prop where
  small : ε≤1
  large : 1≤K
  len : a₀.len≤K
  mass : a₀.density.mass≤K
  inverse : 1/a₀.density.mass≤K
  height : ∀ x,|a₀.u x|≤K
  bend : ∀ x,Frenet.bend a₀.u x≤K
  momentum : ∀ x,|a₀.p x|≤K

variable {a₀ : Sample P ε} (w : a₀.Component) (h₀ : Size a₀ K)
open Label.Sample

def axis (ξ : ℝ) : Axis K ε a₀.density.mass where
  X := a₀.density.pull ξ w.X
  T := a₀.density.pull ξ w.T
  N := a₀.density.pull ξ w.N
  g := a₀.arcSpeed ξ
  u := a₀.density.pull ξ a₀.u
  p := a₀.density.pull ξ a₀.p
  f := a₀.density.pull ξ a₀.f
  q := a₀.density.pull ξ a₀.density.drift
  v := a₀.sliding ξ
  scale := a₀.high
  small := h₀.small
  large := h₀.large
  length := (a₀.length ξ).trans_le h₀.len
  mass := a₀.density.mp
  upper := h₀.mass
  lower := h₀.inverse
  cg := a₀.cg ξ
  df := fun x => (a₀.df_label ξ x).differentiableAt
  cf := a₀.cf_label ξ
  loop := a₀.density.periodic ξ w.bx
  pg := a₀.pg ξ
  pu := a₀.density.periodic ξ a₀.pu
  pf := a₀.density.periodic ξ a₀.pf
  pt := a₀.density.periodic ξ w.bt
  pn := a₀.density.periodic ξ w.bn
  pv := a₀.pv ξ
  pq := a₀.density.periodic ξ a₀.density.loop_drift
  du := a₀.du_label ξ
  dp := a₀.dp_label ξ
  dt := by
    intro y
    convert! (w.dt _).comp y (a₀.density.dp ξ y) using 1
    simp only [arcSpeed,Density.pull]
    ring
  dn := by
    intro y
    convert! (w.dn _).comp y (a₀.density.dp ξ y) using 1
    simp only [arcSpeed,Density.pull]
    ring
  dx := by
    intro y
    convert! (w.dx _).comp y (a₀.density.dp ξ y) using 1
    simp only [arcSpeed,Density.pull]
    ring
  density := a₀.mass_local ξ
  tangential := a₀.tangential ξ
  dq := a₀.q_label ξ
  boundT := fun _ => w.normT _
  boundN := fun _ => w.normN _
  boundU := fun _ => h₀.height _
  boundE := fun _ => h₀.bend _
  boundP := fun _ => h₀.momentum _

theorem integrals (ξ) :
    (axis w h₀ ξ).cost=a₀.diss ∧ total (axis w h₀ ξ).q=0 :=
  ⟨a₀.cost ξ,a₀.density.zero ξ⟩

theorem velocity (ξ y) :
    (axis w h₀ ξ).speed y=a₀.density.pull ξ (fun x =>
      -a₀.f x*w.N x+(a₀.ρ x*w.T x)*
        ((a₀.density.defect x-a₀.density.center-a₀.F x)/a₀.density.b x)) y := by
  simp only [Axis.speed,axis,sliding,Density.pull]
  ring

theorem raw_eq (ξ y) :
    (axis w h₀ ξ).raw y=a₀.density.pull ξ (fun x =>
      bend a₀.u x*w.T x+a₀.p x*w.N x) y := rfl

variable (r₀ : PeriodicRegularPosition) (k₀ : 0<K)

theorem projected (o : ℂ) (L : ℂ →L[ℝ] ℝ) (bL : ∀ z, |L z|≤‖z‖)
    (h₀ : Size (Geometry.sample r₀ k₀) A) (ξ y) :
    (axis (component r₀ k₀ o L bL) h₀ ξ).raw y=
      (Geometry.sample r₀ k₀).density.pull ξ (fun x => L (stress r₀.position x)/K^2) y := by
  rw [raw_eq]
  unfold Density.pull
  generalize (Geometry.sample r₀ k₀).density.param ξ y=x
  simp only [component,Geometry.sample,bend,stress]
  rw [show (curvature r₀.position x:ℂ)^2/2=↑(curvature r₀.position x^2/2:ℝ)
    by push_cast;rfl,←Complex.real_smul,←Complex.real_smul,map_add,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

end

/-! ## Uniform sizes from the bending mass -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}

/-- The lower bound concerns integrated bending. -/
structure Adequate (p : Flow T K M) (c : ℝ) : Prop where
  pos : 0<c
  low : ∀ t∈Icc 0 T,c≤p.energy t

def limitSize (c M : ℝ) := allowance M+1/c

theorem upper_stress (p : Flow T K M) (i : t∈Icc 0 T) (x) :
    Phase.Time.radius (bend (dataAt p t).u x) ((dataAt p t).p x) ≤ M := by
  rw [dataAt,radius]
  change ‖stress (p.shape.position (max 0 t)) x‖/K^2≤M
  rw [max_eq_right i.1]
  let g := p.shape.regularPositionAt i.1
  obtain ⟨j,w,_⟩ := existsUnique_sub_zsmul_mem_Ico p.shape.period_pos x 0
  rw [zero_add] at w
  have l := Ico_subset_Icc_self w
  have h : Function.Periodic (stress (p.shape.position t)) p.shape.period :=
    stress_periodic g.smooth g.regular g.periodic
  rw [←h.sub_zsmul_eq j]
  have e := pow_pos p.zoom 2
  exact (div_le_iff₀ e).mpr (p.envelope t i _ l)

theorem Adequate.bounds (a : Adequate p c) (h : scale K≤1) (i : t∈Icc 0 T) :
    Size (dataAt p t) (limitSize c M) := by
  have b := p.bd
  have k := p.zoom
  have l : p.size t≤M := (div_le_iff₀ k).mpr (p.length t i)
  have s : scale K≤1 := h
  have r : 1+M≤allowance M := by unfold allowance;nlinarith
  have j : M≤allowance M := (le_add_of_nonneg_left zero_le_one).trans r
  have q (x) := pow_le_pow_left₀ (show 0≤Phase.Time.radius (bend (dataAt p t).u x)
      ((dataAt p t).p x) by unfold Phase.Time.radius;positivity) (upper_stress p i x) 2
  have y (x) : bend (dataAt p t).u x≤M := by
    have z := q x
    rw [Phase.Time.radius,Real.sq_sqrt (by positivity)] at z
    exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (sq_nonneg _)) z) b.le
  have v : allowance M≤limitSize c M := le_add_of_nonneg_right (one_div_nonneg.mpr a.pos.le)
  refine ⟨s,((le_add_of_nonneg_right b.le).trans r).trans v,?_,?_,?_,?_,fun x =>
    ((y x).trans j).trans v,?_⟩
  · rw [len _ i.1]
    exact (l.trans j).trans v
  · apply le_trans _ v
    rw [regularized _ i.1]
    have m : 0<scale K := by unfold scale;positivity
    have g := mul_le_mul_of_nonneg_left l (sq_nonneg (scale K))
    have v := mul_le_mul_of_nonneg_right (pow_le_one₀ m.le s (n:=2)) b.le
    unfold allowance
    linarith only [p.bounded i,v,g,b]
  · apply le_trans _ (le_add_of_nonneg_left ((le_trans b.le j)))
    apply one_div_le_one_div_of_le a.pos
    rw [regularized _ i.1]
    apply (a.low _ i).trans
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (by
      rw [←len p i.1]
      exact intervalIntegral.integral_nonneg (dataAt p t).period.le
        (fun x _ => ((dataAt p t).speed x).le)))
  · intro x
    apply le_trans _ (r.trans v)
    have e := y x
    unfold bend at e
    nlinarith only [e,sq_abs ((dataAt p t).u x),sq_nonneg (|(dataAt p t).u x|-1)]
  · intro x
    apply le_trans _ (j.trans v)
    have z := q x
    rw [Phase.Time.radius,Real.sq_sqrt (by positivity)] at z
    apply le_of_sq_le_sq _ b.le
    rw [sq_abs]
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) z

end

/-! ## Joint recovery of both physical components -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}

namespace Axis
structure Aligned (w z₀ : Axis K ε m) : Prop where
  same : z₀.u=w.u
  moment : z₀.p=w.p
  tangent : ∀ x,z₀.T x= -w.N x
  normal : ∀ x,z₀.N x=w.T x
  arc : z₀.g=w.g
  force : z₀.f=w.f
  unit : ∀ x,w.T x^2+w.N x^2=1
variable {w z₀ : Axis K ε m} (e₀ : Aligned w z₀)
include e₀ in

theorem Aligned.square (x) : Planar.N (w.raw x) (z₀.raw x)=w.square x := by
  unfold raw Planar.N energy Axis.square stress2
  rw [e₀.same,e₀.moment,e₀.tangent,e₀.normal]
  linear_combination ((bend w.u x)^2+w.p x^2)*(e₀.unit x)

theorem raw_cap (w : Axis K ε m) (x : ℝ) : |w.raw x|≤2*K := by
  have i := zero_lt_one.trans_le w.large
  have a := mul_le_mul (w.ebd x) (w.boundT x) (abs_nonneg _) i.le
  have b := mul_le_mul (w.boundP x) (w.boundN x) (abs_nonneg _) i.le
  unfold raw
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [a,b]

end Axis

theorem agree (r₀ : PeriodicRegularPosition) (k₀ : 0<K) (o : ℂ)
    (h₀ : Size (Geometry.sample r₀ k₀) A) (ξ) :
    (axis (component r₀ k₀ o Complex.reCLM Complex.abs_re_le_norm) h₀ ξ).Aligned
      (axis (component r₀ k₀ o Complex.imCLM Complex.abs_im_le_norm) h₀ ξ) := by
  refine ⟨rfl,rfl,fun y => ?_,fun y => ?_,rfl,rfl,fun y => ?_⟩
  · simp [axis,component,normal,Density.pull]
  · simp [axis,component,normal,Density.pull]
  · let x := (Geometry.sample r₀ k₀).density.param ξ y
    have r := congrArg (· ^ 2) (tangent_unit r₀.regular x)
    rw [Complex.sq_norm,Complex.normSq_apply] at r
    simp [axis,component,normal,pow_two,Density.pull] at r ⊢
    exact r

/-- Data at a physical time. The two projections use the same bending label. -/
structure Slice (p : Flow T K M) (A m t : ℝ) (F U W : ℝ → ℝ)
    (w : Axis A (scale K) m) : Prop where
  cost : p.loss t=w.cost
  curve : F=w.X
  velocity : U=w.speed
  raw : W=w.raw
  gauge : total w.q=0

structure Coordinate (p : Flow T K M) (A : ℝ) (F U W : ℝ → ℝ → ℝ) : Prop where
  family : Family univ F U
  init : F 0 0=0
  small : scale K≤1
  frame : ∀ t∈Icc 0 T,∃ m, ∃ w : Axis A (scale K) m,
    Slice p A m t (F t) (U t) (W t) w

variable {F U W : ℝ → ℝ → ℝ} (a₁ : SmoothStart p)
variable (j : Adequate p c) (h₁ : scale K≤1) (l₀ : Projection)

def atTime (i : t∈Icc 0 T) := axis (lane p l₀ t) (j.bounds h₁ i) ((path a₁).offset t)

theorem slice (i : t∈Icc 0 T) :
    Slice p (limitSize c M) (dataAt p t).density.mass t
      (positionExt a₁ l₀ t) (Geometry.velocity a₁ l₀ t) (rawAt a₁ l₀ t)
      (atTime a₁ j h₁ l₀ i) := by
  let b := j.bounds h₁ i
  let u := integrals (lane p l₀ t) b ((path a₁).offset t)
  refine ⟨(cost p i.1).symm.trans u.1.symm,(continued (evolution a₁ l₀)).2 t i.1,
    funext fun y => (velocity (lane p l₀ t) b ((path a₁).offset t) y).symm,
    funext fun y => (projected _ _ _ l₀.L l₀.bd _ _ y).symm,u.2⟩

include j h₁ in
theorem coordinate : Coordinate p (limitSize c M) (positionExt a₁ l₀)
    (Geometry.velocity a₁ l₀) (rawAt a₁ l₀) := by
  obtain ⟨f,e⟩ := continued (evolution a₁ l₀)
  refine ⟨f,?_,h₁,fun _ i => ⟨_,_,slice a₁ j h₁ l₀ i⟩⟩
  rw [positionExt,e 0 le_rfl,origin]

end

/-! ## Actual sequences on the common clock -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}

structure Cohort (ps : ∀ n,Flow T (k₁ n) M) (c : ℝ) : Prop where
  smooth : ∀ n,SmoothStart (ps n)
  base : ∀ n,Adequate (ps n) c
  small : ∀ n,scale (k₁ n)≤1
  high : Tendsto k₁ atTop atTop

theorem prepare (a : ∀ n,SmoothStart (ps n)) (b : ∀ n,Adequate (ps n) c)
    (h : Tendsto k₁ atTop atTop) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      Cohort (k₁:=k₁ ∘ j) (fun n => ps (j n)) c := by
  obtain ⟨N,v⟩ := eventually_atTop.1 (ready h (b 0).pos M)
  let j : ℕ → ℕ := fun n => n+N
  have l : StrictMono j := fun _ _ i => Nat.add_lt_add_right i N
  exact ⟨j,l,fun n => a _,fun n => b _,fun n =>
    (v _ (Nat.le_add_left N n)).1.trans (by norm_num),h.comp l.tendsto_atTop⟩

namespace Cohort
variable (u₁ : Cohort ps c)
def pos (l : Projection) (n) := positionExt (u₁.smooth n) l

def rate (l : Projection) (n) := Geometry.velocity (u₁.smooth n) l

def raw (l : Projection) (n) := rawAt (u₁.smooth n) l

def X (l : Projection) (n) := curve (ps n) (u₁.pos l n)
def W (l : Projection) (n) := curve (ps n) (u₁.raw l n)
def U (l : Projection) (n) := curve (ps n) (u₁.rate l n)

include u₁
theorem little : Tendsto (fun n => scale (k₁ n)) atTop (𝓝 0) := by
  simpa only [scale,one_div,Pi.inv_def,Function.comp_def] using
    ((tendsto_pow_atTop (by decide : 2≠0)).comp u₁.high).inv_tendsto_atTop

theorem sub {j : ℕ → ℕ} (l : Tendsto j atTop atTop) :
    Cohort (k₁:=k₁ ∘ j) (fun n => ps (j n)) c :=
  ⟨fun _ => u₁.smooth _,fun _ => u₁.base _,fun _ => u₁.small _,
    u₁.high.comp l⟩

theorem raw_ct (l) (n) :
    ContinuousOn (Function.uncurry (u₁.W l n)) (Icc 0 1 ×ˢ Icc 0 1) := by
  let p := ps n
  have a : Continuous (Function.uncurry (rawAt (u₁.smooth n) l)) := by
    apply (path (u₁.smooth n)).read_ct
      (X:=fun t x => l.L (stress (curveAt p t).position x)/(k₁ n)^2)
    apply (u₁.smooth n).continuous (fun γ x => l.L (stress γ x)/(k₁ n)^2)
    intro I d
    exact (l.L.continuous.comp_continuousOn d.stress_joint_smooth.continuousOn).div_const _
  change ContinuousOn ((Function.uncurry (rawAt (u₁.smooth n) l)) ∘
    (fun z : ℝ×ℝ => (p.phys z.1,z.2))) (Icc 0 1 ×ˢ Icc 0 1)
  apply a.comp_continuousOn
  exact (((p.lipschitz.1.continuousOn).comp continuousOn_fst
    (fun _ i => i.1)).prodMk continuousOn_snd)

theorem co (l) (n) :
    Coordinate (ps n) (limitSize c M) (u₁.pos l n) (u₁.rate l n) (u₁.raw l n) :=
  coordinate (u₁.smooth n) (u₁.base n) (u₁.small n) l

theorem pair (n) (l : s∈Icc 0 1) :
    ∃ w z : Axis (limitSize c M) (scale (k₁ n)) ((ps n).mass s),
    w.Aligned z ∧
    Slice (ps n) _ _ ((ps n).phys s) (u₁.X first n s) (u₁.U first n s) (u₁.W first n s) w ∧
    Slice (ps n) _ _ ((ps n).phys s) (u₁.X second n s) (u₁.U second n s) (u₁.W second n s) z := by
  have i := (ps n).within l
  have e : (dataAt (ps n) ((ps n).phys s)).density.mass=(ps n).mass s := regularized _ i.1
  rw [←e]
  exact ⟨_,_,agree _ _ _ _ _,slice (u₁.smooth n) (u₁.base n) (u₁.small n) first i,
    slice (u₁.smooth n) (u₁.base n) (u₁.small n) second i⟩

end Cohort

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.projected
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.integrals
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.velocity
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Adequate.bounds
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.upper_stress
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.coordinate
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.Aligned.square
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cohort.pair
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cohort.raw_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.prepare
