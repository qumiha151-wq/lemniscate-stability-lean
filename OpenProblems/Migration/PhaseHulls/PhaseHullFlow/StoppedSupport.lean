import PhaseHullFlow.SupportTests

/-! # Support comparisons on both stopped layers of a limiting clock -/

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

variable (prof : Profile u₁ P τ m₁ X Y) (dir : A^2+B^2=1)

include prof dir

theorem forward (i : s∈Icc 0 1) (j : t∈Icc 0 1) (e : s≤t) (w : τ s=τ t) :
    supportAt X Y A B t ≤ supportAt X Y A B s := by
  let k := supportAt X Y A B s
  obtain ⟨d,L,l⟩ := valid prof dir k
  have b (r : ℝ) (h : 0<r) : visible m₁ X Y A B k t ≤ L*(r⁻¹*M^2) := by
    have z := le_of_tendsto_of_tendsto ((read_limit prof dir j k).sub
      (read_limit prof dir i k)) (delayed prof i j L r) (by
        filter_upwards [l] with n u
        exact (u.compare_tests ((ps n).within i) ((ps n).within j)
          ((ps n).mono.monotoneOn i j e) h).2)
    have m : visible m₁ X Y A B k s=0 := hidden prof (le_refl _)
    simpa only [m,sub_zero,delay,w,sub_self,mul_zero,add_zero,zero_add] using z
  have h := ge_of_tendsto ((tendsto_inv_atTop_zero.mul_const (M^2)).const_mul L)
    ((eventually_gt_atTop (0:ℝ)).mono b)
  by_contra! y
  exact (seen prof j y).not_ge (by simpa only [mul_zero,zero_mul] using h)
end Detector

end

/-! ## Recovering energy when the later branch test vanishes -/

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

def calm (ps : ∀ n,Flow T (k₁ n) M) (s : ℝ) : Prop :=
  ∃ m : ℕ → ℕ,Tendsto m atTop atTop ∧ Tendsto (fun n => paid ps s (m n)) atTop (𝓝 0)

variable (prof : Profile u₁ P τ m₁ X Y) (dir : A^2+B^2=1)

include prof dir

theorem prior (i : s∈Icc 0 1) (j : t∈Icc 0 1) (e : s≤t)
    (p₀ : calm ps s) (k₀ : supportAt X Y A B t<k)
    (l : ∀ᶠ n in atTop, Inputs (ps n) c d L (axis dir) (window k)) (h : 0<r) :
    threshold c*visible m₁ X Y A B k s ≤
      (1+baseK c M)*((1+baseK c M)*delay (baseK c M) M L 0 r (τ t-τ s)) := by
  obtain ⟨m,jm,g⟩ := p₀
  have z : 0≤1+baseK c M := add_nonneg zero_le_one (zero_le_one.trans
    (((u₁.annulus 0).bounds (u₁.small 0) ((ps 0).within i)).large))
  have v := (read_limit prof dir i k).comp jm
  have f := ((delayed prof i j L r).comp jm).const_mul (1+baseK c M)
  have y := ((((u₁.little.comp jm).mul_const (baseK c M)).add g).const_mul L)
  have w := le_of_tendsto_of_tendsto (v.const_mul (threshold c))
    ((f.add y).const_mul (1+baseK c M)) (by
      filter_upwards [jm.eventually l,jm.eventually (branch_absent prof dir j k₀)] with n u b
      let p := ps (m n)
      have q := (u.compare_tests (p.within i) (p.within j) (p.mono.monotoneOn i j e) h).1
      change valueJ c p (axis dir) (window k) (p.phys t)=0 at b
      rw [b,zero_sub,abs_neg] at q
      exact (u.from_early (p.within i)).trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans q) z) (le_refl _)) z))
  simpa only [zero_mul,add_zero,mul_zero] using w
end Detector

end

/-! ## Backward comparison at a limit of slices of small cost -/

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

theorem backward (i : s∈Icc 0 1) (j : t∈Icc 0 1) (e : τ s=τ t)
    (h : s∈closure {x | x∈Icc (0:ℝ) 1 ∧ x≤t ∧ calm ps x}) :
    supportAt X Y A B s ≤ supportAt X Y A B t := by
  by_contra! z
  obtain ⟨k,l,u⟩ := exists_between z
  have b : 0<threshold c*visible m₁ X Y A B k s := by
    have g := (u₁.annulus 0).pos
    exact mul_pos (by unfold threshold;positivity) (seen prof i u)
  obtain ⟨d,L,l₀⟩ := valid prof dir k
  obtain ⟨x,m,v⟩ := mem_closure_iff_seq_limit.mp h
  have g : Tendsto x atTop (𝓝[Icc 0 1] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨v,Eventually.of_forall (fun n => (m n).1)⟩
  have a₀ := ((visible_ct prof A B k s i).tendsto.comp g).const_mul (threshold c)
  have v₀ := (prof.clock.scale.cont s i).tendsto.comp g
  let D := 1+baseK c M
  have y (r : ℝ) (a : 0<r) :
      threshold c*visible m₁ X Y A B k s ≤ D*(D*(L*(r⁻¹*M^2))) := by
    have q := ((((tendsto_const_nhds (x:=τ t)).sub v₀).const_mul (r*baseK c M)).add_const
      ((r⁻¹+0)*M^2)).const_mul L
    have z₀ := le_of_tendsto_of_tendsto a₀ ((q.const_mul D).const_mul D)
      (Eventually.of_forall fun n => prior prof dir (m n).1 j (m n).2.1 (m n).2.2 l l₀ a)
    simpa only [e,sub_self,mul_zero,zero_add,add_zero] using z₀
  have w := ge_of_tendsto ((((tendsto_inv_atTop_zero.mul_const (M^2)).const_mul L).const_mul D).const_mul D)
    ((eventually_gt_atTop (0:ℝ)).mono y)
  exact b.not_ge (by simpa only [zero_mul,mul_zero] using w)
end Detector

end

/-! ## Low cost subsequences from positive material clock speeds -/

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

theorem calm_of_active (u₁ : Batch ps c C) (i : s∈Icc 0 1) (h : s∈active ps) :
    calm ps s := by
  have e : 0<Weighted.topSpeed (weights ps) s := h
  have f : ∃ᶠ n in atTop,Weighted.topSpeed (weights ps) s/2<weights ps n s :=
    frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun n => ((ps n).speed_bounds (trim s)).1)) (half_lt_self e)
  choose m b d using fun n => ((eventually_ge_atTop n).and_frequently f).exists
  have y : Tendsto m atTop atTop := tendsto_atTop_mono b tendsto_id
  refine ⟨m,y,?_⟩
  let D := (T+M^2)/(Weighted.topSpeed (weights ps) s/2)
  have u := (u₁.little.comp y).mul_const (baseK c M+D)
  rw [zero_mul] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u ?_ ?_
  · intro n
    exact mul_nonneg (dataAt (ps (m n)) ((ps (m n)).phys s)).high.le (spend_pos _)
  intro n
  let p := ps (m n)
  have l : p.loss (p.phys s)≤D := p.loss_bound (half_pos e) (by
    have v := (d n).le
    rwa [weights,trim_eq i] at v)
  have j := p.within i
  let S := dataAt p (p.phys s)
  have w : S.len≤baseK c M := ((u₁.annulus (m n)).bounds (u₁.small (m n)) j).len
  have a := forced_cost S zero_lt_one
  have q : S.diss≤D := (cost p j.1).trans_le l
  exact mul_le_mul_of_nonneg_left (a.trans (by simpa only [one_mul,inv_one] using add_le_add w q)) S.high.le
end Detector

end

/-! ## The two endpoint intervals of the limiting physical clock -/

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

theorem initial (e : Ends T a b τ) (j : s∈Icc 0 a) :
    supportAt X Y A B a ≤ supportAt X Y A B s :=
  forward prof dir ⟨j.1,j.2.trans e.first.2⟩ e.first j.2 ((e.before j).trans e.start.symm)

theorem initial_eq (e : Ends T a b τ) (j : s∈Icc 0 a) (h : calm ps 0) :
    supportAt X Y A B s = supportAt X Y A B a := by
  have u : (0:ℝ)∈Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  exact le_antisymm ((forward prof dir u ⟨j.1,j.2.trans e.first.2⟩ j.1
    (e.scale.start.trans (e.before j).symm)).trans
      (backward prof dir u e.first (e.scale.start.trans e.start.symm)
        (subset_closure ⟨u,e.first.1,h⟩))) (initial prof dir e j)

theorem terminal (e : Ends T a b τ) (j : t∈Icc b 1) :
    supportAt X Y A B t = supportAt X Y A B b := by
  have i : t∈Icc 0 1 := ⟨e.last.1.trans j.1,j.2⟩
  have y := e.stop.trans (e.after j).symm
  refine (forward prof dir e.last i j.1 y).antisymm (backward prof dir e.last i y ?_)
  have m : Phase.Transport.Moving τ (active ps) := by
    have v := prof.clock.supported
    rw [clockVol,ae_restrict_iff' measurableSet_Ioc] at v
    exact v.mono fun x z w => z (Ioo_subset_Ioc_self w)
  apply Metric.mem_closure_iff.mpr
  intro δ h
  obtain ⟨x,u,v⟩ := exists_between (max_lt e.ordered (show b-δ<b by linarith only [h]))
  have k : x∈inside T τ := by rw [←e.live];exact ⟨(le_max_left _ _).trans_lt u,v⟩
  obtain ⟨z,⟨w,l⟩,r⟩ := e.scale.some m k.1 e.last (k.2.2.trans_eq e.stop.symm)
  have q : z∈Icc 0 1 := ⟨k.1.1.trans w.le,l.le.trans e.last.2⟩
  refine ⟨z,⟨q,l.le.trans j.1,calm_of_active u₁ q r⟩,?_⟩
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr l)]
  linarith only [(le_max_right _ _).trans_lt u,w]
end Detector

end

/-! ## Support comparisons in the whole clock -/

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

variable (prof : Profile u₁ P τ m₁ X Y) (law : Distribution u₁ τ m₁ ν)
    (run : PhysicalPhase ps P K H τ m₁ ρ (inPhase m₁ τ ν X Y X)
      (inPhase m₁ τ ν X Y Y) W₁ W₂ Z)
    (e : Ends T a b τ) (dir : A^2+B^2=1)

include prof e dir

theorem representative (i : s∈Icc 0 1) :
    ∃ x∈Icc a b,τ x=τ s ∧ supportAt X Y A B x≤supportAt X Y A B s ∧
      (0<τ s ∨ calm ps 0 → supportAt X Y A B s=supportAt X Y A B x) := by
  rcases le_total s a with h|h
  · have k : s∈Icc 0 a := ⟨i.1,h⟩
    refine ⟨a,⟨le_rfl,e.ordered.le⟩,e.start.trans (e.before k).symm,initial prof dir e k,?_⟩
    exact fun z => initial_eq prof dir e k (z.resolve_left (e.before k).not_gt)
  rcases le_total s b with j|j
  · exact ⟨s,⟨h,j⟩,rfl,le_rfl,fun _ => rfl⟩
  have k : s∈Icc b 1 := ⟨j,i.2⟩
  have w := terminal prof dir e k
  exact ⟨b,⟨e.ordered.le,le_rfl⟩,e.stop.trans (e.after k).symm,w.ge,fun _ => w⟩

include law run

theorem common_support (i : s∈Icc 0 1) :
    supportAt X Y A B a ≤ supportAt X Y A B s := by
  obtain ⟨x,k,_,h,_⟩ := representative prof e dir i
  exact ((trace_strict prof law run e dir).monotoneOn ⟨le_rfl,e.ordered.le⟩ k k.1).trans h

omit e in
theorem strict_support (i : s∈Icc 0 1) (j : t∈Icc 0 1) (l : τ s<τ t)
    (z : 0<τ s ∨ calm ps 0) : supportAt X Y A B s < supportAt X Y A B t := by
  obtain ⟨a,b,e⟩ := choose_ends prof.clock.scale
  obtain ⟨x,k,h,_,u⟩ := representative prof e dir i
  obtain ⟨y,m,w,v,_⟩ := representative prof e dir j
  have q : x<y := lt_of_not_ge fun r => l.not_ge (w.symm.trans_le
    (((e.strict run.strict).monotoneOn m k r).trans_eq h))
  exact (u z).trans_lt ((trace_strict prof law run e dir k m q).trans_le v)
end Detector

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Detector.forward
#print axioms MigrationGeometry.PhaseHulls.Detector.prior
#print axioms MigrationGeometry.PhaseHulls.Detector.backward
#print axioms MigrationGeometry.PhaseHulls.Detector.calm_of_active
#print axioms MigrationGeometry.PhaseHulls.Detector.initial
#print axioms MigrationGeometry.PhaseHulls.Detector.initial_eq
#print axioms MigrationGeometry.PhaseHulls.Detector.terminal
#print axioms MigrationGeometry.PhaseHulls.Detector.representative
#print axioms MigrationGeometry.PhaseHulls.Detector.common_support
#print axioms MigrationGeometry.PhaseHulls.Detector.strict_support
