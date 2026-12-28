import PhaseHullFlow.HullCriterion

/-! # Uniform transfer from a limiting profile to finite scales -/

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

open Detector

namespace Disk
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

variable (prof : Profile u₁ P τ m₁ X Y)
include prof

theorem all_directions (ε : ℝ) (h : 0<ε) :
    ∀ᶠ n in atTop,∀ s∈Icc (0:ℝ) 1,∀ A B,∀ dir : A^2+B^2=1,∀ x∈Icc (0:ℝ) 1,
      |screen X Y A B s x-projectionAt u₁ (axis dir) n s x| < ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp prof.one.2.1 _ (half_pos h),
    Metric.tendstoUniformlyOn_iff.mp prof.two.2.1 _ (half_pos h)] with n l r
  intro s i A B dir x j
  have a : (s,x)∈Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 3 := ⟨i,window3 j⟩
  specialize l _ a
  specialize r _ a
  simp only [Function.uncurry,Real.dist_eq] at l r ⊢
  unfold projectionAt screen projected along Batch.pos at *
  rw [axis_read (u₁.smooth n) dir i,lift_eq prof.one i (window3 j),lift_eq prof.two i (window3 j)]
  have u (a b x y : ℝ) : dot A B a b-dot A B x y=dot A B (a-x) (b-y) := by unfold dot;ring
  rw [u]
  exact lt_of_le_of_lt (unit_mod dir _ _) (by linarith only [l,r])

theorem support_uniform (ε : ℝ) (h : 0<ε) :
    ∀ᶠ n in atTop,∀ s∈Icc (0:ℝ) 1,∀ A B,∀ dir : A^2+B^2=1,
      dist (height (ps n) (axis dir) ((ps n).phys s)) (supportAt X Y A B s)<ε := by
  filter_upwards [all_directions prof ε h] with n l
  intro s i A B dir
  have y : Continuous (screen X Y A B s) :=
    (screen_ct prof).comp (continuous_const.prodMk continuous_id)
  obtain ⟨x,j,w,u⟩ := peak_max zero_lt_one y.continuousOn
  have z : Continuous (projectionAt u₁ (axis dir) n s) := read_cont (u₁.smooth n) _ i
  obtain ⟨v,r,k,m⟩ := peak_max zero_lt_one z.continuousOn
  rw [param (u₁.smooth n) _ i,Real.dist_eq,abs_lt]
  change -ε<peak 1 (projectionAt u₁ (axis dir) n s)-peak 1 (screen X Y A B s) ∧
    peak 1 (projectionAt u₁ (axis dir) n s)-peak 1 (screen X Y A B s)<ε
  constructor
  · linarith only [w,m x j,(abs_lt.mp (l s i A B dir x j)).2]
  · linarith only [k,u v r,(abs_lt.mp (l s i A B dir v r)).1]
end Disk

end

/-! ## Transfer of a phase disk to original curves -/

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

open Detector

namespace Disk
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

variable (prof : Profile u₁ P τ m₁ X Y) (law : Distribution u₁ τ m₁ ν)
    (run : PhysicalPhase ps P K H τ m₁ ρ (inPhase m₁ τ ν X Y X)
      (inPhase m₁ τ ν X Y Y) W₁ W₂ Z)
    (e : Ends T a b τ) (dir : A^2+B^2=1)

def supports (X Y : ℝ → ℝ → ℝ) (a r : ℝ) :=
  ∃ z : ℂ,∀ A B,∀ v : A^2+B^2=1,(axis v).L z+r≤supportAt X Y A B a

include prof law run e
theorem transfer_disk (h : supports X Y a (2*r)) (u : 0<r) :
    ∀ᶠ n in atTop,common (ps n) r := by
  obtain ⟨z,d⟩ := h
  filter_upwards [support_uniform prof r u] with n l
  apply of_disk (z₀:=z) (u₁.smooth n)
  intro t i A B j
  have k := (ps n).range i
  have g := l _ k A B j
  rw [(ps n).left i,Real.dist_eq] at g
  linarith only [d A B j,common_support prof law run e j k,(abs_lt.mp g).1]

omit e law run in
theorem joint_support :
    Continuous (fun v : (ℝ × ℝ) × ℝ => supportAt X Y v.1.1 v.1.2 v.2) := by
  let F (v : (ℝ × ℝ) × ℝ) (x : ℝ) := screen X Y v.1.1 v.1.2 v.2 x
  have g : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ => (p.1.2,p.2)) :=
    continuous_fst.snd.prodMk continuous_snd
  have u : Continuous (Function.uncurry F) :=
    (continuous_fst.fst.fst.mul ((joint prof.one).comp g)).add
      (continuous_fst.fst.snd.mul ((joint prof.two).comp g))
  exact isCompact_Icc.continuous_sSup (f:=F) u
end Disk

end

/-! ## Moving clock values and directions in the same subsequence -/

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

open Detector

namespace Disk
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

variable {aa bb ss tt rr : ℕ → ℝ} {m : ℕ → ℕ}

theorem near_limit {a₁ b₁ : ℕ → ℝ}
    (h : Tendsto b₁ atTop (𝓝 x)) (l : ∀ ε>0,∀ᶠ n in atTop,dist (a₁ n) (b₁ n)<ε) :
    Tendsto a₁ atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε i
  filter_upwards [Metric.tendsto_nhds.mp h _ (half_pos i),l _ (half_pos i)] with n y z
  exact lt_of_le_of_lt (dist_triangle _ (b₁ n) _) (by linarith only [y,z])

variable (prof : Profile u₁ P τ m₁ X Y)
include prof

theorem moving_time (u : Tendsto m atTop atTop) (i : ∀ n,ss n∈Icc 0 T)
    (v : Tendsto (fun n => (ps (m n)).time (ss (m n))) atTop (𝓝 s)) (k : s∈Icc 0 1) :
    Tendsto (ss ∘ m) atTop (𝓝 (τ s)) := by
  refine near_limit ((prof.clock.scale.cont s k).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨v,Eventually.of_forall fun n => (ps (m n)).range (i (m n))⟩)) ?_
  intro ε h
  filter_upwards [u.eventually (Metric.tendstoUniformlyOn_iff.mp prof.clock.physical ε h)] with n q
  have w := q _ ((ps (m n)).range (i (m n)))
  rw [(ps (m n)).left (i (m n)),dist_comm] at w
  exact w

theorem moving_height (u : Tendsto m atTop atTop) (i : ∀ n,ss n∈Icc 0 T)
    (j : ∀ n,aa n^2+bb n^2=1) (w : Tendsto (fun n => (aa (m n),bb (m n))) atTop (𝓝 (A,B)))
    (v : Tendsto (fun n => (ps (m n)).time (ss (m n))) atTop (𝓝 s)) :
    Tendsto (fun n => height (ps (m n)) (axis (j (m n))) (ss (m n)))
      atTop (𝓝 (supportAt X Y A B s)) := by
  refine near_limit (((joint_support prof).tendsto _).comp (w.prodMk_nhds v)) ?_
  intro ε h
  filter_upwards [u.eventually (support_uniform prof ε h)] with n q
  have g := q _ ((ps (m n)).range (i (m n))) _ _ (j (m n))
  rw [(ps (m n)).left (i (m n))] at g
  exact g
end Disk

end

/-! ## The limiting times and unit normal of a separating line -/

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

open Detector

namespace Disk
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

variable {aa bb ss tt rr : ℕ → ℝ} {m : ℕ → ℕ}

theorem compact_data (i : ∀ n,ss n∈Icc 0 1) (l : ∀ n,tt n∈Icc 0 1)
    (j : ∀ n,aa n^2+bb n^2=1) :
    ∃ s∈Icc (0:ℝ) 1,∃ t∈Icc (0:ℝ) 1,∃ A B,A^2+B^2=1 ∧
      ∃ m : ℕ → ℕ,Tendsto m atTop atTop ∧ Tendsto (ss ∘ m) atTop (𝓝 s) ∧
        Tendsto (tt ∘ m) atTop (𝓝 t) ∧ Tendsto (fun n => (aa (m n),bb (m n))) atTop (𝓝 (A,B)) := by
  let R := Icc (-1:ℝ) 1
  let U := Icc (0:ℝ) 1
  let f := fun n => ((ss n,tt n),aa n,bb n)
  have h (n) : f n∈(U ×ˢ U) ×ˢ (R ×ˢ R) := by
    refine ⟨⟨i n,l n⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      simp only [f] <;> nlinarith only [j n,sq_nonneg (aa n),sq_nonneg (bb n)]
  obtain ⟨⟨⟨s,t⟩,A,B⟩,⟨⟨u,v⟩,_⟩,m,k,w⟩ := ((isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq h
  refine ⟨s,u,t,v,A,B,?_,m,k.tendsto_atTop,w.fst_nhds.fst_nhds,w.fst_nhds.snd_nhds,w.snd_nhds⟩
  have g := (w.snd_nhds.fst_nhds.pow 2).add (w.snd_nhds.snd_nhds.pow 2)
  exact tendsto_nhds_unique g (tendsto_const_nhds.congr' (Eventually.of_forall
    fun n => (j (m n)).symm))
end Disk

end

/-! ## Uniform positive margins by contradiction -/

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

open Detector

namespace Disk
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

variable {aa bb ss tt rr : ℕ → ℝ} {m : ℕ → ℕ}

variable (prof : Profile u₁ P τ m₁ X Y) (law : Distribution u₁ τ m₁ ν)
    (run : PhysicalPhase ps P K H τ m₁ ρ (inPhase m₁ τ ν X Y X)
      (inPhase m₁ τ ν X Y Y) W₁ W₂ Z)
    (e : Ends T a b τ) (dir : A^2+B^2=1)

include prof law run

theorem transfer_gap (q : 0<δ) (i : ∀ n,ss n∈Icc 0 T) (l : ∀ n,tt n∈Icc 0 T)
    (g : ∀ n,ss n+δ≤tt n) (h : (∀ n,δ≤ss n) ∨ calm ps 0) (r : Tendsto rr atTop (𝓝 0)) :
    ∃ n,margin (ps n) (ss n) (tt n) (rr n) := by
  by_contra! bad
  have w (n : ℕ) :
      ∃ A B,∃ j : A^2+B^2=1,
        height (ps n) (axis j) (tt n)<height (ps n) (axis j) (ss n)+rr n := by
    by_contra! y
    exact bad n (of_gap (u₁.smooth n) (i n) (l n) y)
  choose aa bb j z using w
  obtain ⟨s,k,t,v,A,B,dir,m,u,vs,vt,vj⟩ := compact_data
    (ss:=fun n => (ps n).time (ss n)) (tt:=fun n => (ps n).time (tt n))
    (fun n => (ps n).range (i n)) (fun n => (ps n).range (l n)) j
  have y := moving_time prof u i vs k
  have b := moving_time prof u l vt v
  have p := le_of_tendsto_of_tendsto (y.add_const δ) b
    (Eventually.of_forall (fun n => g (m n)))
  have a : 0<τ s ∨ calm ps 0 := h.imp_left (fun d =>
    q.trans_le (ge_of_tendsto' y fun n => d (m n)))
  have f := strict_support prof law run dir k v (by linarith only [p,q]) a
  have e := le_of_tendsto_of_tendsto (moving_height prof u l j vj vt)
    ((moving_height prof u i j vj vs).add (r.comp u))
    (Eventually.of_forall fun n => (z (m n)).le)
  exact f.not_ge (by simpa only [add_zero] using e)
end Disk

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Disk.all_directions
#print axioms MigrationGeometry.PhaseHulls.Disk.support_uniform
#print axioms MigrationGeometry.PhaseHulls.Disk.transfer_disk
#print axioms MigrationGeometry.PhaseHulls.Disk.joint_support
#print axioms MigrationGeometry.PhaseHulls.Disk.moving_time
#print axioms MigrationGeometry.PhaseHulls.Disk.moving_height
#print axioms MigrationGeometry.PhaseHulls.Disk.compact_data
#print axioms MigrationGeometry.PhaseHulls.Disk.transfer_gap
