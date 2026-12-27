import LengthGrowth.LongChords.FiniteLoss

/-! # Cumulative losses on a single subsequence -/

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

variable {D₁ : ℝ → Field → ℝ} {L : ℕ → ℝ → Field → ℝ}

def accrued (L₁ : ℝ → Field → ℝ) (t : ℝ) (q) := prim (fun s => L₁ s q) t
structure Cumulative (B : ℝ) (D₁ : ℝ → Field → ℝ) : Prop where
  zero : ∀ q,D₁ 0 q=0
  inc : ∀ s t,s≤t → Positive (B*(t-s)) (fun q => D₁ t q-D₁ s q)

theorem accrued_inc {L₁ : ℝ → Field → ℝ} (l : ∀ s,Positive B (L₁ s))
    (p : ∀ q,Continuous (fun s => L₁ s q)) :
    Cumulative B (accrued L₁) := by
  refine ⟨fun q => by simp [accrued,prim],?_⟩
  intro s t i
  have e (q) : accrued L₁ t q-accrued L₁ s q=∫ x in s..t,L₁ x q := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      ((p q).intervalIntegrable 0 s (μ:=volume)) ((p q).intervalIntegrable s t)
    rw [accrued,accrued,prim,prim]
    linarith only [h]
  constructor
  · intro q r
    simp only [e,(l _).add]
    exact intervalIntegral.integral_add ((p q).intervalIntegrable _ _) ((p r).intervalIntegrable _ _)
  · intro a q
    simp only [e,(l _).scale,intervalIntegral.integral_const_mul]
  · intro q j
    rw [e]
    exact intervalIntegral.integral_nonneg i (fun x _ => (l x).pos _ j)
  intro q
  rw [e]
  have v := intervalIntegral.norm_integral_le_of_norm_le_const (a:=s) (b:=t)
    (f:=fun x => L₁ x q) (C:=B*‖q‖) (fun x _ => by
      rw [Real.norm_eq_abs];exact (l x).bound _)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr i)] at v
  exact v.trans_eq (by ring)

theorem Cumulative.time (d : Cumulative B D₁) (q s t) :
    dist (D₁ s q) (D₁ t q)≤ B*‖q‖*dist s t := by
  wlog h : t≤s generalizing s t
  · rw [dist_comm,dist_comm s]
    exact this t s (le_of_not_ge h)
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
  exact ((d.inc t s h).bound q).trans_eq (by ring)
theorem Cumulative.space (d : Cumulative B D₁) (s q r) :
    dist (D₁ s q) (D₁ s r)≤ B*|s| *dist q r := by
  rcases le_total 0 s with l|l
  · simpa only [d.zero,sub_zero,abs_of_nonneg l] using (d.inc 0 s l).lip q r
  simpa only [d.zero,zero_sub,dist_neg_neg,abs_of_nonpos l] using (d.inc s 0 l).lip q r
end Dissipation
end Material
end Recovery

end

/-! ## Simultaneous extraction of the cumulative loss -/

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

variable {D₁ : ℝ → Field → ℝ} {L : ℕ → ℝ → Field → ℝ}

theorem Cumulative.extract (b : 0≤B) (h : ∀ n,Cumulative B (L n)) :
    ∃ j : ℕ → ℕ,StrictMono j ∧ ∃ D₁ : ℝ → Field → ℝ,Cumulative B D₁ ∧
      ∀ t q,Tendsto (fun n => L (j n) t q) atTop (𝓝 (D₁ t q)) := by
  let F (n : ℕ) (z : ℝ × Field) := L n z.1 z.2
  have m (z : ℝ × Field) : ∃ C,∀ n,|F n z|≤C := by
    refine ⟨B*‖z.2‖*dist z.1 0,fun n => ?_⟩
    simpa only [(h n).zero,Real.dist_eq,sub_zero] using (h n).time z.2 z.1 0
  have p (z : ℝ × Field) : ∃ D : ℝ,0≤D ∧ ∀ n w,dist z w<1 → dist (F n z) (F n w)≤D*dist z w := by
    refine ⟨B*‖z.2‖+B*|z.1|+B,by positivity,?_⟩
    intro n w close
    apply (dist_triangle _ (L n w.1 z.2) _).trans
    have a := (h n).time z.2 z.1 w.1
    have d := (h n).space w.1 z.2 w.2
    have u : |w.1|≤|z.1|+1 := by
      have k := le_max_left (dist z.1 w.1) (dist z.2 w.2)
      rw [Prod.dist_eq] at close
      linarith only [k,close,abs_sub_abs_le_abs_sub w.1 z.1,Real.dist_eq w.1 z.1,dist_comm w.1 z.1]
    have v : dist z.2 w.2≤dist z w := by rw [Prod.dist_eq];exact le_max_right _ _
    have i : dist z.1 w.1≤dist z w := by rw [Prod.dist_eq];exact le_max_left _ _
    refine (add_le_add a d).trans ?_
    have k := mul_le_mul_of_nonneg_left i (show 0≤B*‖z.2‖ by positivity)
    have l := mul_le_mul_of_nonneg_left v (show 0≤B*(|z.1|+1) by positivity)
    have x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u b) (dist_nonneg (x:=z.2) (y:=w.2))
    linarith only [k,l,x]
  obtain ⟨j,e,D₀,g⟩ := diagonal F m p
  let D₁ (s q) := D₀ (s,q)
  have k (s q) : Tendsto (fun n => L (j n) s q) atTop (𝓝 (D₁ s q)) := g _
  refine ⟨j,e,D₁,⟨?_,?_⟩,k⟩
  · intro q
    exact tendsto_nhds_unique (k 0 q)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((h (j n)).zero q).symm))
  intro s t l
  exact Positive.close (fun n => (h (j n)).inc s t l) (fun q => (k t q).sub (k s q))
end Dissipation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.accrued_inc
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Cumulative.time
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Cumulative.space
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Cumulative.extract
