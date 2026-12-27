import LengthGrowth.LongChords.StressWeights

/-! # Finite approximation along compact stress fibers -/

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

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

open Oscillation.Rotor.Moments Testing Geometry
namespace ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Batch ps c C}
  {B : ℝ}

variable {A D₀ : Mark → ℝ} {φ ψ : ℝ → ℝ}

variable {o : ℂ}

def cutoff (o : ℂ) (r : ℝ) (v : ℂ) : ℝ := max 0 (min 1 (2-2*dist v o/r))

theorem cutoff_uc (o r) : UniformContinuous (cutoff o r) :=
  by
  have h := ((LipschitzWith.id.const_min 1).const_max 0).uniformContinuous
  have d : UniformContinuous (fun v => dist v o) := uniformContinuous_id.dist uniformContinuous_const
  have p := (Real.uniformContinuous_const_mul (x:=2/r)).comp d
  have t := h.comp ((uniformContinuous_const (b:=(2:ℝ))).sub p)
  unfold cutoff
  simpa only [Function.comp_def,id_eq,div_mul_eq_mul_div] using t

theorem cutoff_mem (o r v) : cutoff o r v∈Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem cutoff_one {v : ℂ} (i : v∈Metric.ball o (r/2)) : cutoff o r v=1 := by
  have a := Metric.mem_ball.mp i
  have b : 0<r := by linarith only [a,dist_nonneg (x:=v) (y:=o)]
  have d : 2*dist v o/r≤1 := (div_le_iff₀ b).mpr (by linarith)
  rw [cutoff,min_eq_left (by linarith),max_eq_right zero_le_one]

theorem cutoff_zero {v : ℂ} (b : 0<r) (i : v∉Metric.ball o r) : cutoff o r v=0 := by
  have a := le_of_not_gt (mt Metric.mem_ball.mpr i)
  have d : 2≤2*dist v o/r := (le_div_iff₀ b).mpr (by linarith)
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr d))

theorem localize (a : Continuous A) (b : Continuous D₀)
    (h : ∀ z∈box c M,forceVector z=o → |A z-D₀ z|<ε) :
    ∃ r : ℝ,0<r ∧ ∀ z∈box c M,forceVector z∈Metric.ball o r → |A z-D₀ z|≤ε := by
  let F := box c M ∩ {z | ε≤|A z-D₀ z|}
  have k : IsCompact F := (compact c M).inter_right (isClosed_le continuous_const (a.sub b).abs)
  have g : o∈(forceVector '' F)ᶜ := fun ⟨z,⟨i,j⟩,e⟩ => (h z i e).not_ge j
  obtain ⟨r,q,y⟩ := Metric.isOpen_iff.mp (k.image force_ct).isClosed.isOpen_compl _ g
  exact ⟨r,q,fun z i l => le_of_not_gt fun v => (y l) ⟨z,⟨i,v.le⟩,rfl⟩⟩
end ForceTest
end Label
end Material
end Recovery

end

/-! ## Patching two force tests -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

open Oscillation.Rotor.Moments Testing Geometry
namespace ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Batch ps c C}
  {B : ℝ}

variable {A D₀ : Mark → ℝ} {φ ψ : ℝ → ℝ}

variable {o : ℂ}

def blend (A D₀ : Mark → ℝ) (o : ℂ) (r : ℝ) (z : Mark) :=
  A z*cutoff o r (forceVector z) + D₀ z*(1-cutoff o r (forceVector z))

theorem blend_ct (a : Continuous A) (d : Continuous D₀) (o r) : Continuous (blend A D₀ o r) :=
  (a.mul ((cutoff_uc _ _).continuous.comp force_ct)).add
    (d.mul (continuous_const.sub ((cutoff_uc _ _).continuous.comp force_ct)))

theorem blend_vanish (v₁ : Profile u₁ P τ m₁ Y₁ Y₂)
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

theorem blend_bound {q₁ q₂ q : ℝ} (h : 0<r) {v : ℂ}
    (a : v∈Metric.ball o r → |q-q₁|≤ε) (d : v∉Metric.ball o (r/2) → |q-q₂|≤ε) :
    |q-(q₁*cutoff o r v + q₂*(1-cutoff o r v))|≤ε := by
  by_cases i : v∈Metric.ball o (r/2)
  · simpa [cutoff_one i] using a (Metric.ball_subset_ball (by linarith : r/2≤r) i)
  by_cases j : v∈Metric.ball o r
  · obtain ⟨m,n⟩ := cutoff_mem o r v
    rw [abs_le]
    have k := abs_le.mp (a j)
    have g := abs_le.mp (d i)
    constructor
    · linarith only [mul_le_mul_of_nonneg_right k.1 m,mul_le_mul_of_nonneg_right g.1 (sub_nonneg.mpr n)]
    · linarith only [mul_le_mul_of_nonneg_right k.2 m,mul_le_mul_of_nonneg_right g.2 (sub_nonneg.mpr n)]
  simpa [cutoff_zero h j] using d i
end ForceTest
end Label
end Material
end Recovery

end

/-! ## Finite compact patching of force tests -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

open Oscillation.Rotor.Moments Testing Geometry
namespace ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Batch ps c C}
  {B : ℝ}

variable {A D₀ : Mark → ℝ} {φ ψ : ℝ → ℝ}

variable {o : ℂ}

theorem glue (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (a : Continuous A)
    (h : ∀ w∈forceVector '' box c M,∀ ε : ℝ,0<ε → ∃ D₀ : Mark → ℝ,
      Continuous D₀ ∧ Vanish u₁ D₀ ∧ ∀ z∈box c M,forceVector z=w → |A z-D₀ z|<ε) :
    Vanish u₁ A := by
  classical
  apply closure a
  intro ε e
  let F := forceVector '' box c M
  choose D₁ d i l using fun w : F => h w w.property ε e
  choose r b q using fun w : F => localize a (d w) (l w)
  let G (w : F) := Metric.ball (w:ℂ) (r w/2)
  have cover : F ⊆ ⋃ w : F,G w :=
    fun w j => mem_iUnion.mpr ⟨⟨w,j⟩,Metric.mem_ball_self (half_pos (b _))⟩
  obtain ⟨s,y⟩ := ((compact c M).image force_ct).elim_finite_subcover G
    (fun _ => Metric.isOpen_ball) cover
  have step (t : Finset F) : ∃ D₀ : Mark → ℝ,Continuous D₀ ∧ Vanish u₁ D₀ ∧
      ∀ z∈box c M, forceVector z ∈ ⋃ w∈t,G w → |A z-D₀ z|≤ε := by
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
end ForceTest
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.cutoff_uc
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.cutoff_mem
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.cutoff_one
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.cutoff_zero
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.localize
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.blend_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.blend_vanish
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.blend_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.glue
