import LengthGrowth.LongChords.ZeroIntervals

/-! # Cumulative dissipation and absolute continuity across a zero set -/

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
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {z₀ : ∀ n,Axis K (ρ n) (M₀ n)}

variable {G : ℝ → ℝ} {j : ℕ → ℕ}

structure Distribution (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ) (j : ℕ → ℕ) : Prop where
  indices : StrictMono j
  mono : Monotone G
  inc : ∀ a∈unitSeg,∀ b∈unitSeg,
    Tendsto (fun n => ∫ x in a..b,F (j n) x) atTop (𝓝 (G b-G a))

theorem extract_distribution (c₁ : ∀ n,Continuous (X₀ n)) (p : ∀ n x,0≤X₀ n x)
    (t : ∀ n,total (X₀ n)≤B) :
    ∃ j G,Distribution X₀ G j := by
  have l (n) : Monotone (prim (X₀ n)) := by
    intro x y u
    rw [←sub_nonneg,prim_inc (c₁ n)]
    exact intervalIntegral.integral_nonneg u (fun _ _ => p _ _)
  have r : Monotone trim := fun a b i =>
    max_le_max le_rfl (min_le_min le_rfl i)
  obtain ⟨j,i,G,a,b⟩ := increasing_selection (fun n => (l n).comp r) (fun x =>
    ⟨B,fun n => by
      dsimp only [Function.comp_apply]
      rw [abs_of_nonneg (by simpa only [prim,intervalIntegral.integral_same] using l n (trim_mem x).1)]
      exact (l n (trim_mem x).2).trans (t n)⟩)
  refine ⟨j,G,i,a,?_⟩
  intro u p v q
  simpa only [Function.comp_apply,trim_eq p,trim_eq q,prim_inc (c₁ _)] using
    (b v).sub (b u)

theorem Distribution.top (d : Distribution X₀ G j) (t : ∀ n,total (X₀ n)≤B) :
    G 1-G 0≤B :=
  le_of_tendsto (d.inc 0 (left_mem_Icc.mpr zero_le_one) 1 (right_mem_Icc.mpr zero_le_one))
    (Eventually.of_forall fun n => t (j n))

def burn (w : Axis K ε m) (x : ℝ) := w.g x*w.f x^2

theorem burn_nn (w : Axis K ε m) (x) : 0≤burn w x :=
  mul_nonneg (w.pg' x).le (sq_nonneg _)

end

/-! ## Total loss on disjoint arcs -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {z₀ : ∀ n,Axis K (ρ n) (M₀ n)}

variable {G : ℝ → ℝ} {j : ℕ → ℕ}

open AbsolutelyContinuousOnInterval
variable {E : ℕ × (ℕ → ℝ × ℝ)}

theorem sum_arcs (e : E∈disjWithin 0 1) (a : Continuous f) (p : ∀ x,0≤f x) :
    (∑ i∈Finset.range E.1,|∫ x in (E.2 i).1..(E.2 i).2,f x|)≤total f := by
  let U (i) := uIoc (E.2 i).1 (E.2 i).2
  have h : (⋃ i∈Finset.range E.1,U i)⊆Ioc 0 1 := by
    rw [←uIoc_of_le zero_le_one]
    exact iUnion₂_subset fun i t => uIoc_subset_uIoc_of_uIcc_subset_uIcc
      (uIcc_subset_uIcc (e.1 i t).1 (e.1 i t).2)
  calc
    _ ≤ ∑ i∈Finset.range E.1,∫ x in U i,f x := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Real.norm_eq_abs,abs_of_nonneg (p _)] using
        (intervalIntegral.norm_integral_le_integral_norm_uIoc
          (a:=(E.2 i).1) (b:=(E.2 i).2) (f:=f) (μ:=volume))
    _ = ∫ x in ⋃ i∈Finset.range E.1,U i,f x := by
      exact (integral_biUnion_finset _ (s:=U) (fun _ _ => measurableSet_uIoc) e.2
        (fun _ _ => (a.intervalIntegrable _ _).def')).symm
    _ ≤ _ := by
      rw [total,intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_mono_set (a.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall p) (Eventually.of_forall fun _ => @h _)

theorem Distribution.disjoint (d : Distribution X₀ G j) (c₁ : ∀ n,Continuous (X₀ n))
    (p : ∀ n x,0≤X₀ n x) (t : ∀ n,total (X₀ n)≤B) (e : E∈disjWithin 0 1) :
    (∑ i∈Finset.range E.1,dist (G (E.2 i).1) (G (E.2 i).2))≤B := by
  have k (i) (v : i∈Finset.range E.1) := e.1 i v
  simp only [uIcc_of_le zero_le_one] at k
  simp only [Real.dist_eq]
  apply le_of_tendsto (tendsto_finsetSum _ fun i v =>
    (d.inc _ (k i v).2 _ (k i v).1).abs)
  refine Eventually.of_forall fun n => ?_
  refine le_trans (le_of_eq ?_) ((sum_arcs e (c₁ (j n)) (p (j n))).trans (t (j n)))
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_symm,abs_neg]

end

/-! ## Extending increment bounds across the zero set -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {z₀ : ∀ n,Axis K (ρ n) (M₀ n)}

variable {G : ℝ → ℝ} {j : ℕ → ℕ}

def Increment (G f : ℝ → ℝ) :=
  ∀ a∈unitSeg,∀ b∈unitSeg,a≤b → |f b-f a|≤G b-G a

theorem cross_zero (p : Continuous f) (w : Continuous g) (z : ∀ x,g x≤0 → f x=0)
    (h : MonotoneOn G unitSeg)
    (k : ∀ a∈unitSeg,∀ b∈unitSeg,a≤b → (∀ x∈Icc a b,0<g x) → |f b-f a|≤G b-G a) :
    Increment G f := by
  intro a i b j o
  let S := Icc a b ∩ {x | g x≤0}
  by_cases e : S.Nonempty
  · have s : IsCompact S := isCompact_Icc.inter_right (isClosed_le w continuous_const)
    obtain ⟨u,m⟩ := s.exists_isLeast e
    obtain ⟨v,n⟩ := s.exists_isGreatest e
    have l : Icc a b ⊆ unitSeg := Icc_subset_Icc i.1 j.2
    have d := l m.1.1
    have r := l n.1.1
    have A : |f u-f a|≤G u-G a := by
      rcases m.1.1.1.eq_or_lt with t|t
      · simp [t]
      apply le_of_tendsto (((p.sub (continuous_const (y:=f a))).abs.continuousAt
        (x:=u)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio u)))
      filter_upwards [Ioo_mem_nhdsLT t] with y e₁
      have b₁ := e₁.2.le.trans m.1.1.2
      have j₁ := l (show y∈Icc a b from ⟨e₁.1.le,b₁⟩)
      refine (k a i y j₁ e₁.1.le ?_).trans (sub_le_sub ?_ le_rfl)
      · intro x q
        exact lt_of_not_ge fun f₀ => (q.2.trans_lt e₁.2).not_ge
          (m.2 (show x∈S from ⟨⟨q.1,q.2.trans b₁⟩,f₀⟩))
      · exact h j₁ d e₁.2.le
    have B : |f b-f v|≤G b-G v := by
      rcases n.1.1.2.eq_or_lt with t|t
      · simp [t]
      apply le_of_tendsto ((((continuous_const (y:=f b)).sub p).abs.continuousAt
        (x:=v)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi v)))
      filter_upwards [Ioo_mem_nhdsGT t] with y e₁
      have b₁ := n.1.1.1.trans e₁.1.le
      have j₁ := l (show y∈Icc a b from ⟨b₁,e₁.2.le⟩)
      refine (k y j₁ b j e₁.2.le ?_).trans (sub_le_sub_left (h r j₁ e₁.1.le) _)
      intro x q
      exact lt_of_not_ge fun f₀ => (e₁.1.trans_le q.1).not_ge
        (n.2 (show x∈S from ⟨⟨b₁.trans q.1,q.2⟩,f₀⟩))
    have w₀ := h d r (m.2 n.1)
    rw [z _ m.1.2,zero_sub,abs_neg] at A
    rw [z _ n.1.2,sub_zero] at B
    exact (abs_sub _ _).trans (by linarith only [A,B,w₀])
  exact k a i b j o (fun x l => lt_of_not_ge fun u => e ⟨x,l,u⟩)

end

/-! ## Absolute continuity from cumulative loss and an integrable density -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {z₀ : ∀ n,Axis K (ρ n) (M₀ n)}

variable {G : ℝ → ℝ} {j : ℕ → ℕ}

open AbsolutelyContinuousOnInterval
variable {E : ℕ × (ℕ → ℝ × ℝ)}

theorem Increment.dist (t : Increment G f) (i : a∈unitSeg) (l : b∈unitSeg) :
    dist (f a) (f b) ≤ dist (G a) (G b) := by
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total a b with u|u
  · rw [abs_sub_comm,abs_sub_comm (G a)]
    exact (t a i b l u).trans (le_abs_self _)
  exact (t b l a i u).trans (le_abs_self _)

theorem by_distribution (d : Distribution X₀ G j) (c₁ : ∀ n,Continuous (X₀ n))
    (p : ∀ n x,0≤X₀ n x) (t : ∀ n,total (X₀ n)≤B)
    (k : ∀ r : ℝ,0<r → ∃ l : ℝ → ℝ,AbsolutelyContinuousOnInterval l 0 1 ∧
      Increment (fun x => r*G x+l x) f) : AbsolutelyContinuousOnInterval f 0 1 := by
  apply (absolutelyContinuousOnInterval_iff _ _ _).mpr
  intro ε m
  have b : 0≤B := (sub_nonneg.mpr (d.mono zero_le_one)).trans (d.top t)
  let r := ε/(2*(B+1))
  have a : 0<r := by unfold r;positivity
  have h : r*(2*(B+1))=ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨l,s,g⟩ := k r a
  obtain ⟨δ,r₁,z⟩ := (absolutelyContinuousOnInterval_iff _ _ _).mp s _ (half_pos m)
  refine ⟨δ,r₁,fun E w i => ?_⟩
  have q := mul_le_mul_of_nonneg_left (d.disjoint c₁ p t w) a.le
  have u := z E w i
  refine lt_of_le_of_lt (b:=∑ i∈Finset.range E.1,
    (r*dist (G (E.2 i).1) (G (E.2 i).2)+dist (l (E.2 i).1) (l (E.2 i).2))) ?_ ?_
  · apply Finset.sum_le_sum
    intro v e
    obtain ⟨m₁,m₂⟩ := w.1 v e
    rw [uIcc_of_le zero_le_one] at m₁ m₂
    refine (g.dist m₁ m₂).trans ?_
    simp only [Real.dist_eq,add_sub_add_comm,←mul_sub]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos a]
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  linarith only [q,u,h,a]

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.extract_distribution
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Distribution.top
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Distribution.disjoint
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.cross_zero
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.by_distribution
