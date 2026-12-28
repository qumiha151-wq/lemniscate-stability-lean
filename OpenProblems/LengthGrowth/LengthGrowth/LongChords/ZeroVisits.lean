import LengthGrowth.LongChords.ZeroDensity

/-! # Stress recovery and weighted convergence on the common clock -/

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
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

def canon (F : ℝ → ℝ → ℝ) (s : ℝ) := rightLim (F s)

theorem Trace.canon {R₀ : ℕ → ℝ → ℝ → ℝ} (a : Trace A b R₀ Y₁) :
    Trace A b R₀ (Zero.canon Y₁) := by
  refine ⟨a.finite,fun t i => (a.bv _ i).version,?_⟩
  intro j u σ s i l m x g
  have e : prim (Zero.canon Y₁ s) x=prim (Y₁ s) x :=
    intervalIntegral.integral_congr_ae (((a.bv _ i).version_ae).mono fun _ p _ => p)
  dsimp only
  rw [e]
  exact a.reads u i l m x g

def atSlice (H : ℕ → ℝ → ℝ → ℝ) (σ : ℕ → ℝ) (n) := H n (σ n)

structure Visit (z₁ : Cohort ps c) (τ μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ)
    (σ : ℕ → ℝ) (s D : ℝ) : Prop where
  limit : Limit z₁ τ μ Y₁ Y₂
  mem : s∈unitSeg
  seq : ∀ n,σ n∈unitSeg
  approaches : Tendsto σ atTop (𝓝 s)
  loss : ∀ n,(ps n).loss ((ps n).phys (σ n))≤D

namespace Visit
variable (v₁ : Visit z₁ τ μ Y₁ Y₂ σ s D)
include v₁

theorem sub (d : Tendsto j atTop atTop) :
    Visit (z₁.sub d) τ μ Y₁ Y₂ (σ ∘ j) s D :=
  ⟨v₁.limit.sub d,v₁.mem,fun _ => v₁.seq _,v₁.approaches.comp d,fun _ => v₁.loss _⟩

theorem masses : Tendsto (fun n => (ps n).mass (σ n)) atTop (𝓝 (μ s)) :=
  v₁.limit.masses.tendsto_comp ((show ContinuousOn μ unitSeg by
    simpa only [uIcc_of_le zero_le_one] using v₁.limit.clocks.ac.continuousOn) s v₁.mem)
    (tendsto_nhdsWithin_iff.mpr ⟨v₁.approaches,Eventually.of_forall v₁.seq⟩)

theorem selectW (l : Projection) :
    ∃ j : ℕ → ℕ,StrictMono j ∧ ∃ P,Uniform (atSlice (z₁.W l) σ ∘ j) P := by
  apply stress_selection (K:=limitSize c M) (D:=D) z₁.little
  intro n
  obtain ⟨_,w,h⟩ := (z₁.co l n).frame _ ((ps n).within (v₁.seq n))
  exact ⟨_,w,h.raw,h.cost.ge.trans (v₁.loss n)⟩

theorem selectX (l : Projection) :
    ∃ j : ℕ → ℕ,StrictMono j ∧ ∃ F,BV (limitSize c M) (box c M T) F ∧
      ∀ x,Tendsto (fun n => atSlice (z₁.X l) σ (j n) x) atTop (𝓝 (F x)) :=
  bv_selection (fun n => z₁.slices l _ _ (v₁.seq n))
end Visit

end

/-! ## Identifying the limiting stress square in either projection -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

def xsq (z₁ : Cohort ps c) (σ : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  Planar.N (z₁.W first n (σ n) x) (z₁.W second n (σ n) x)

namespace Visit
variable (v₁ : Visit z₁ τ μ Y₁ Y₂ σ s D)
variable (u₀ : Uniform (atSlice (z₁.W first) σ) P₁)
variable (v₂ : Uniform (atSlice (z₁.W second) σ) P₂)
include v₁ u₀ v₂

theorem columns (k : Tendsto j atTop atTop)
    (lim : ∀ x,Tendsto (fun n => z₁.X first (j n) (σ (j n)) x) atTop (𝓝 (F₁ x)))
    (lim' : ∀ x,Tendsto (fun n => z₁.X second (j n) (σ (j n)) x) atTop (𝓝 (F₂ x))) :
    Column (limitSize c M) D (μ s) (fun n => scale (k₁ (j n)))
      (fun n => (ps (j n)).mass (σ (j n)))
      (atSlice (z₁.X first) σ ∘ j) (atSlice (z₁.W first) σ ∘ j) (xsq z₁ σ ∘ j)
      F₁ P₁ (fun x => N (P₁ x) (P₂ x)) ∧
    Column (limitSize c M) D (μ s) (fun n => scale (k₁ (j n)))
      (fun n => (ps (j n)).mass (σ (j n)))
      (atSlice (z₁.X second) σ ∘ j) (atSlice (z₁.W second) σ ∘ j) (xsq z₁ σ ∘ j)
      F₂ P₂ (fun x => N (P₁ x) (P₂ x)) := by
  have t (x) : Tendsto (Function.uncurry (xsq z₁ σ ∘ j)) (atTop ×ˢ 𝓝 x)
      (𝓝 (N (P₁ x) (P₂ x))) :=
    (((u₀.sub k).joint x).pow 2).add (((v₂.sub k).joint x).pow 2)
  refine ⟨⟨z₁.little.comp k,v₁.masses.comp k,?_,u₀.sub k,t,lim⟩,
    ⟨z₁.little.comp k,v₁.masses.comp k,?_,v₂.sub k,t,lim'⟩⟩
  · intro n
    obtain ⟨w,z,a,d,h⟩ := z₁.pair _ (v₁.seq (j n))
    refine ⟨w,d.cost.ge.trans (v₁.loss _),d.curve,d.raw,funext fun x => ?_⟩
    simp only [Function.comp_apply,xsq,d.raw,h.raw,a.square]
  · intro n
    obtain ⟨w,z,a,d,h⟩ := z₁.pair _ (v₁.seq (j n))
    refine ⟨z,h.cost.ge.trans (v₁.loss _),h.curve,h.raw,funext fun x => ?_⟩
    simp only [Function.comp_apply,xsq,d.raw,h.raw,a.square,Axis.square,a.same,a.moment]

end Visit

end

/-! ## Recovery of positions and stress from moving slices -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

namespace Visit
variable (v₁ : Visit z₁ τ μ Y₁ Y₂ σ s D)
variable (u₀ : Uniform (atSlice (z₁.W first) σ) P₁)
variable (v₂ : Uniform (atSlice (z₁.W second) σ) P₂)
include v₁ u₀ v₂

omit u₀ v₂ in
theorem views :
    ∃ j : ℕ → ℕ,StrictMono j ∧ ∃ F₁ F₂,
      rightLim F₁=canon Y₁ s ∧ rightLim F₂=canon Y₂ s ∧
      (∀ x,Tendsto (fun n => z₁.X first (j n) (σ (j n)) x) atTop (𝓝 (F₁ x))) ∧
      (∀ x,Tendsto (fun n => z₁.X second (j n) (σ (j n)) x) atTop (𝓝 (F₂ x))) := by
  obtain ⟨a,d,f,u,e⟩ := v₁.selectX first
  obtain ⟨b,l,g,v,t⟩ := (v₁.sub d.tendsto_atTop).selectX second
  have i := d.comp l
  refine ⟨a ∘ b,i,f,g,?_,?_,fun x => (e x).comp l.tendsto_atTop,t⟩
  · have r := v₁.limit.fst
    apply right_eq u (r.bv _ v₁.mem)
    apply bv_unique u (r.bv _ v₁.mem)
    exact fun x k => tendsto_nhds_unique (bv_prim (fun n => r.finite (a n) _ (v₁.seq _)) e k)
      (r.reads d.tendsto_atTop v₁.mem (fun _ => v₁.seq _) (v₁.approaches.comp d.tendsto_atTop) x k)
  · have r := v₁.limit.snd
    apply right_eq v (r.bv _ v₁.mem)
    apply bv_unique v (r.bv _ v₁.mem)
    exact fun x k => tendsto_nhds_unique (bv_prim (fun n => r.finite ((a ∘ b) n) _
      (v₁.seq _)) t k) (r.reads i.tendsto_atTop v₁.mem (fun _ => v₁.seq _)
        (v₁.approaches.comp i.tendsto_atTop) x k)

theorem identify : Regular (μ s) (canon Y₁ s) (canon Y₂ s) P₁ P₂ := by
  obtain ⟨j,k,f,g,a,b,x,y⟩ := v₁.views
  obtain ⟨r,t⟩ := v₁.columns u₀ v₂ k.tendsto_atTop x y
  have z : Continuous (fun x => N (P₁ x) (P₂ x)) := (u₀.ct.pow 2).add (v₂.ct.pow 2)
  rw [←a,←b]
  exact ⟨v₁.limit.pos v₁.mem,u₀.ct,v₂.ct,u₀.loop,v₂.loop,r.positive z,
    fun _ i => r.right_derivative z i,fun _ i => t.right_derivative z i⟩

theorem reciprocal :
    (∫⁻ x,(ENNReal.ofReal (rad P₁ P₂ x))⁻¹ ∂sliceVol)≤
      ENNReal.ofReal (limitSize c M*limitSize c M) := by
  obtain ⟨j,k,_,_,_,_,x,y⟩ := v₁.views
  exact (v₁.columns u₀ v₂ k.tendsto_atTop x y).1.inverse

theorem local_position {φ : ℕ → ℝ} (h : Tendsto φ atTop (𝓝 x))
    (p : 0<N (P₁ x) (P₂ x)) :
    Tendsto (fun n => z₁.X first n (σ n) (φ n)) atTop (𝓝 (canon Y₁ s x)) ∧
    Tendsto (fun n => z₁.X second n (σ n) (φ n)) atTop (𝓝 (canon Y₂ s x)) := by
  have e (a : ℕ → ℕ) (d : Tendsto a atTop atTop) :
      ∃ j : ℕ → ℕ,
      Tendsto (fun n => z₁.X first (a (j n)) (σ (a (j n))) (φ (a (j n)))) atTop
        (𝓝 (canon Y₁ s x)) ∧
      Tendsto (fun n => z₁.X second (a (j n)) (σ (a (j n))) (φ (a (j n)))) atTop
        (𝓝 (canon Y₂ s x)) := by
    obtain ⟨j,k,f,g,l,r,w,t⟩ := (v₁.sub d).views
    obtain ⟨α,β⟩ := (v₁.sub d).columns (u₀.sub d) (v₂.sub d) k.tendsto_atTop w t
    rw [←l,←r,(α.derivative p).continuousAt.continuousWithinAt.rightLim_eq,
      (β.derivative p).continuousAt.continuousWithinAt.rightLim_eq]
    exact ⟨j,α.moving p (h.comp (d.comp k.tendsto_atTop)),
      β.moving p (h.comp (d.comp k.tendsto_atTop))⟩
  exact ⟨subseq_limit fun i l => (e i l).imp fun _ w => w.1,
    subseq_limit fun i l => (e i l).imp fun _ w => w.2⟩
end Visit

end

/-! ## Uniqueness gives convergence without a further extraction -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

theorem Uniform.closed {V : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : ∀ j : ℕ → ℕ,Tendsto j atTop atTop → ∃ k : ℕ → ℕ,Uniform (V ∘ j ∘ k) f) :
    Uniform V f := by
  obtain ⟨_,u⟩ := h id tendsto_id
  refine ⟨u.ct,u.loop,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε i
  by_contra t
  rw [eventually_atTop] at t
  push Not at t
  choose j d x r using t
  obtain ⟨k,g⟩ := h j (tendsto_atTop_mono (f:=id) d tendsto_id)
  obtain ⟨n,z⟩ := (Metric.tendstoUniformly_iff.mp g.conv _ i).exists
  exact (z (x (k n))).not_ge (r (k n))

def readStress (μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s : ℝ) :
    (ℝ → ℝ) × (ℝ → ℝ) := by
  classical
  exact if e : ∃ P : (ℝ → ℝ) × (ℝ → ℝ),Regular (μ s) (canon Y₁ s) (canon Y₂ s) P.1 P.2
    then e.choose else (0,0)
def fieldX (μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s : ℝ) := (readStress μ Y₁ Y₂ s).1
def fieldY (μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s : ℝ) := (readStress μ Y₁ Y₂ s).2

theorem readStress_eq (e : Regular (μ s) (canon Y₁ s) (canon Y₂ s) P₁ P₂) :
    P₁=fieldX μ Y₁ Y₂ s ∧ P₂=fieldY μ Y₁ Y₂ s := by
  have i : ∃ P : (ℝ → ℝ) × (ℝ → ℝ),Regular (μ s) (canon Y₁ s) (canon Y₂ s) P.1 P.2 :=
    ⟨(P₁,P₂),e⟩
  unfold fieldX fieldY readStress
  rw [dif_pos i]
  exact e.unique i.choose_spec

namespace Visit
variable (v₁ : Visit z₁ τ μ Y₁ Y₂ σ s D)
include v₁
theorem convergence :
    Uniform (atSlice (z₁.W first) σ) (fieldX μ Y₁ Y₂ s) ∧
    Uniform (atSlice (z₁.W second) σ) (fieldY μ Y₁ Y₂ s) := by
  have u (j : ℕ → ℕ) (k : Tendsto j atTop atTop) :
      ∃ n,Uniform (atSlice (z₁.W first) σ ∘ j ∘ n) (fieldX μ Y₁ Y₂ s) ∧
          Uniform (atSlice (z₁.W second) σ ∘ j ∘ n) (fieldY μ Y₁ Y₂ s) := by
    obtain ⟨a,l,f,t⟩ := (v₁.sub k).selectW first
    obtain ⟨b,d,g,r⟩ := ((v₁.sub k).sub l.tendsto_atTop).selectW second
    have e := t.sub d.tendsto_atTop
    have z := (((v₁.sub k).sub l.tendsto_atTop).sub d.tendsto_atTop).identify e r
    obtain ⟨y,w⟩ := readStress_eq z
    exact ⟨a ∘ b,y ▸ e,w ▸ r⟩
  exact ⟨Uniform.closed fun j k => (u j k).imp fun _ w => w.1,
    Uniform.closed fun j k => (u j k).imp fun _ w => w.2⟩

theorem regular :
    Regular (μ s) (canon Y₁ s) (canon Y₂ s) (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s) :=
  v₁.identify v₁.convergence.1 v₁.convergence.2
end Visit

end

/-! ## Physical-time support and the weighted norm of stress errors -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

namespace Limit
variable (e : Limit z₁ τ μ Y₁ Y₂)
include e

theorem fields :
    Spatial ps (z₁.W first) (fieldX μ Y₁ Y₂) (2*limitSize c M) ∧
    Spatial ps (z₁.W second) (fieldY μ Y₁ Y₂) (2*limitSize c M) := by
  have c₀ (l : Projection) (n t) (i : t∈unitSeg) (x) (_ : x∈unitSeg) :
      |z₁.W l n t x|≤2*limitSize c M := by
    obtain ⟨_,w,h⟩ := (z₁.co l n).frame _ ((ps n).within i)
    unfold Cohort.W curve
    rw [h.raw]
    exact w.raw_cap _
  have v t (i : t∈unitSeg) (j : ℕ → ℕ) (k : Tendsto j atTop atTop) D
      (r : ∀ n,(ps (j n)).loss ((ps (j n)).phys t)≤D) :
      Visit (z₁.sub k) τ μ Y₁ Y₂ (fun _ => t) t D :=
    ⟨e.sub k,i,fun _ => i,tendsto_const_nhds,r⟩
  exact ⟨⟨z₁.raw_ct first,c₀ first,fun t i j k D r =>
      (v t i j k D r).convergence.1.conv.tendstoUniformlyOn⟩,
    ⟨z₁.raw_ct second,c₀ second,fun t i j k D r =>
      (v t i j k D r).convergence.2.conv.tendstoUniformlyOn⟩⟩

theorem active_visit (i : s∈unitSeg) (a : s∈active ps) :
    ∃ j : ℕ → ℕ,∃ k : Tendsto j atTop atTop,∃ D,
    Visit (z₁.sub k) τ μ Y₁ Y₂ (fun _ => s) s D := by
  have h : 0<Weighted.topSpeed (weights ps) s := a
  choose j l w using e.fields.1.observe.cross h
  refine ⟨j,tendsto_atTop_mono l tendsto_id,(T+M^2)/(Weighted.topSpeed (weights ps) s/2),
    e.sub (tendsto_atTop_mono l tendsto_id),i,fun _ => i,tendsto_const_nhds,fun n => (ps (j n)).loss_bound (half_pos h) ?_⟩
  have f := (w n).le
  rwa [weights,trim_eq i] at f

theorem regular (i : s∈unitSeg) (a : s∈active ps) :
    Regular (μ s) (canon Y₁ s) (canon Y₂ s) (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s) := by
  obtain ⟨_,_,_,w⟩ := e.active_visit i a
  exact w.regular

theorem weighted :
    ∃ X Y : ℝ → Field, StronglyMeasurable X ∧ StronglyMeasurable Y ∧
      (∀ᵐ s ∂clockVol,0<deriv τ s →
        Regular (μ s) (canon Y₁ s) (canon Y₂ s) (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s) ∧
        ∀ x : unitSeg, X s x=fieldX μ Y₁ Y₂ s x ∧ Y s x=fieldY μ Y₁ Y₂ s x) ∧
      Tendsto (fun n => ∫ t,(ps n).alpha t*
        gap₂ (field (z₁.W first n t)) (field (z₁.W second n t)) (X t) (Y t)
          ∂clockVol) atTop (𝓝 0) := by
  obtain ⟨a,b⟩ := e.fields
  refine ⟨_,_,a.strong,b.strong,?_,a.paired b⟩
  filter_upwards [e.clocks.supported,ae_restrict_mem measurableSet_Ioc] with s q l
  intro h
  have i := Ioc_subset_Icc_self l
  exact ⟨e.regular i (q h),fun x => ⟨a.equals i (q h) x,b.equals i (q h) x⟩⟩
end Limit

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Trace.canon
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.selectW
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.masses
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.columns
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.identify
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.reciprocal
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.local_position
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.convergence
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.regular
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Limit.regular
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Limit.weighted
