import LengthGrowth.LongChords.LocalDissipation
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Spatial loss as a positive functional and a common diagonal -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

theorem diagonal {E₀ : Type*} [MetricSpace E₀] [Nonempty E₀] [TopologicalSpace.SeparableSpace E₀]
    (F : ℕ → E₀ → ℝ)
    (a : ∀ z,∃ C : ℝ,∀ n,|F n z|≤C)
    (b : ∀ z,∃ D : ℝ,0≤D ∧ ∀ n w,dist z w<1 → dist (F n z) (F n w)≤D*dist z w) :
    ∃ j : ℕ → ℕ,StrictMono j ∧ ∃ G : E₀ → ℝ,∀ z,Tendsto (fun n => F (j n) z) atTop (𝓝 (G z)) := by
  let d := TopologicalSpace.denseSeq E₀
  choose C c using fun i => a (d i)
  let K := Set.pi (univ : Set ℕ) (fun i => Icc (-C i) (C i))
  have p : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have y (n : ℕ) : (fun i => F n (d i))∈K := fun i _ => abs_le.mp (c i n)
  obtain ⟨r,_,j,h,l⟩ := p.tendsto_subseq y
  have e (z) : CauchySeq (fun n => F (j n) z) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε i
    obtain ⟨D,k,g⟩ := b z
    obtain ⟨v,q⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq E₀) z
      (min 1 (ε/(3*(D+1)))) (by positivity)
    have u (n) : dist (F (j n) z) (F (j n) (d v))<ε/3 := by
      apply (g _ _ (lt_min_iff.mp q).1).trans_lt
      have w := (lt_div_iff₀ (by positivity : 0<3*(D+1))).mp (lt_min_iff.mp q).2
      change dist z (d v)*(3*(D+1))<ε at w
      linarith only [w,dist_nonneg (x:=z) (y:=d v)]
    have t : Tendsto (fun n => F (j n) (d v)) atTop (𝓝 (r v)) :=
      tendsto_pi_nhds.mp l v
    obtain ⟨m,k₁⟩ := Metric.cauchySeq_iff.mp t.cauchySeq (ε/3) (by positivity)
    refine ⟨m,fun n a o b => ?_⟩
    have v₁ := k₁ n a o b
    linarith only [v₁,u n,u o,
      dist_triangle (F (j n) z) (F (j n) (d v)) (F (j o) (d v)),
      dist_triangle_right (F (j n) z) (F (j o) z) (F (j o) (d v))]
  choose G y using fun z => cauchySeq_tendsto_of_complete (e z)
  exact ⟨j,h,G,y⟩
end Dissipation
end Material
end Recovery

end

/-! ## Positive bounded spatial functionals -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

def extendField (Q : Field) (x : ℝ) := Q ⟨trim x,trim_mem x⟩

theorem extend_ct (Q : Field) : Continuous (extendField Q) :=
  Q.continuous.comp (trim_ct.subtype_mk trim_mem)
theorem extend_eq (Q : Field) (i : x∈Icc 0 1) : extendField Q x=Q ⟨x,i⟩ := by
  simp only [extendField,trim_eq i]
theorem extend_field (h : ContinuousOn q (Icc 0 1)) (i : x∈Icc 0 1) :
    extendField (field q) x=q x :=
  (extend_eq _ i).trans (field_eq h _)

def acting (u₁ : Batch ps c C) (n : ℕ) (t : ℝ) (Q : Field) := expenditure u₁ (extendField Q) n t

structure Positive (B : ℝ) (L : Field → ℝ) : Prop where
  add : ∀ q r,L (q+r)=L q+L r
  scale : ∀ (a : ℝ) q,L (a • q)=a*L q
  pos : ∀ q,0≤q → 0≤L q
  bound : ∀ q,|L q|≤B*‖q‖

variable {L : Field → ℝ}

theorem Positive.sub (h : Positive B L) (q r) : L (q-r)=L q-L r := by
  rw [sub_eq_add_neg,←neg_one_smul ℝ r,h.add,h.scale,neg_one_mul,sub_eq_add_neg]

theorem Positive.lip (h : Positive B L) (q r) : dist (L q) (L r)≤B*dist q r := by
  rw [Real.dist_eq,dist_eq_norm,←h.sub]
  exact h.bound _

theorem Positive.mono (h : Positive B L) {q r} (l : q≤r) : L q≤L r := by
  have t := h.pos _ (sub_nonneg.mpr l)
  rwa [h.sub,sub_nonneg] at t

theorem Positive.close {F : ℕ → Field → ℝ} (h : ∀ n, Positive B (F n))
    (v : ∀ q,Tendsto (fun n => F n q) atTop (𝓝 (L q))) : Positive B L := by
  constructor
  · intro q r
    exact tendsto_nhds_unique (v _) (((v q).add (v r)).congr'
      (Eventually.of_forall fun n => ((h n).add _ _).symm))
  · intro u q
    exact tendsto_nhds_unique (v _) (((v q).const_mul u).congr'
      (Eventually.of_forall fun n => ((h n).scale _ _).symm))
  · exact fun q p => ge_of_tendsto' (v _) (fun n => (h n).pos q p)
  · exact fun q => le_of_tendsto' (v q).abs (fun n => (h n).bound q)
end Dissipation
end Material
end Recovery

end

/-! ## The actual finite-frequency functionals -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

theorem acting_ct (u₁ : Batch ps c C) (n) (Q) :
    Continuous (fun t => acting u₁ n t Q) :=
  expenditure_ct u₁ (extend_ct Q) n

theorem acting_field (u₁ : Batch ps c C) (n t) (h : Continuous q) :
    acting u₁ n t (field q)=expenditure u₁ q n t := by
  unfold acting expenditure lossTest pair
  apply congrArg (·*weights ps n t)
  apply intervalIntegral.integral_congr
  intro x i
  rw [uIcc_of_le zero_le_one] at i
  simp only [extend_field h.continuousOn i]

theorem acting_one (u₁ : Batch ps c C) (n t) :
    acting u₁ n t 1=(ps n).span-weights ps n t := expenditure_one u₁ n t

theorem acting_positive (u₁ : Batch ps c C) (n t) :
    Positive (T+M^2) (acting u₁ n t) := by
  let w := movingFrame u₁ first n t
  let H (x) := w.g x*w.f x^2
  have k : Continuous H := w.cg.mul (w.df.continuous.pow 2)
  have r (q : Field) : acting u₁ n t q=pair H (extendField q)*weights ps n t := by
    change pair (extendField q) H*_=_
    simp only [pair,mul_comm]
  have i := (ps n).speed_bounds (trim t)
  have j : 0≤weights ps n t := i.1
  constructor
  · intro q y
    rw [r,r,r,show extendField (q+y)=fun x => extendField q x+extendField y x from rfl,
      pair_add k (extend_ct q) (extend_ct y),add_mul]
  · intro a q
    rw [r,r]
    simp only [pair,extendField,ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm _ a,
      intervalIntegral.integral_const_mul,mul_assoc]
  · intro q l
    exact mul_nonneg (loss_pos u₁ (q:=extendField q) (fun _ _ => l _) n t) j
  intro q
  change |pair (extendField q) H*weights ps n t|≤_
  rw [abs_mul,abs_of_nonneg j]
  have l := pair_abs (extend_ct q) k (B:=‖q‖)
    (fun _ _ => (Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm _ _))
  apply (mul_le_mul_of_nonneg_right l j).trans
  have b : norm₁ H=pair (fun _ => 1) H := by
    unfold norm₁ pair
    apply intervalIntegral.integral_congr
    intro x _
    simp only [one_mul]
    exact abs_of_nonneg (mul_nonneg (w.pg' x).le (sq_nonneg _))
  rw [b,mul_assoc,show pair (fun _ => 1) H*weights ps n t=(ps n).span-weights ps n t
    from expenditure_one u₁ n t,mul_comm]
  exact mul_le_mul_of_nonneg_right ((sub_le_self _ j).trans (ps n).span_up) (norm_nonneg _)
end Dissipation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.diagonal
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.extend_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.extend_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.extend_field
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Positive.sub
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Positive.lip
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Positive.mono
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Positive.close
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.acting_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.acting_field
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.acting_one
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.acting_positive
