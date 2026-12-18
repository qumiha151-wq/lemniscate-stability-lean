import SolitonClassification.Preparation.Direction

/-! # An oblique affine coordinate system -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {n : ℕ} {o v y : Space (n+1)} {j : Fin (n+1)}
    {F : Set (Space (n+1) → ℝ)} {r : ℝ}

def across (o : Space (n+1)) (x : Space n) :=
  o+prepend (x,0)

def slant (o v : Space (n+1)) (z : Space n × ℝ) :=
  across o z.1+z.2 • v

def depth (o v y : Space (n+1)) := (y 0-o 0)/v 0

def straighten (o v y : Space (n+1)) : Space n × ℝ :=
  (Fin.tail (y-o-depth o v y • v),depth o v y)

theorem across_smooth (o : Space (n+1)) : ContDiff ℝ ω (across o) :=
  contDiff_const.add ((prepend_smooth n).comp (contDiff_id.prodMk contDiff_const))

theorem slant_smooth (o v : Space (n+1)) : ContDiff ℝ ω (slant o v) :=
  ((across_smooth o).comp contDiff_fst).add (contDiff_snd.smul contDiff_const)

theorem straighten_smooth (o v : Space (n+1)) : ContDiff ℝ ω (straighten o v) := by
  have a : ContDiff ℝ ω (depth o v) := by
    unfold depth;simp only [div_eq_mul_inv];fun_prop
  refine ContDiff.prodMk ?_ a
  apply contDiff_pi.mpr;intro i
  exact (contDiff_apply ℝ ℝ i.succ).comp
    ((contDiff_id.sub contDiff_const).sub (a.smul contDiff_const))

theorem across_zero (o : Space (n+1)) : across o 0=o := by
  have e : prepend ((0:Space n),0)=0 := by
    funext i;cases i using Fin.cases <;> simp [prepend]
  rw [across,e,add_zero]

theorem slant_zero (o v : Space (n+1)) : slant o v 0=o := by
  change across o 0+(0:ℝ) • v=o
  rw [across_zero,zero_smul,add_zero]

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {n : ℕ} {o v y : Space (n+1)} {j : Fin (n+1)}
    {F : Set (Space (n+1) → ℝ)} {r : ℝ}

theorem depth_slant (o : Space (n+1)) (d : v 0≠0) (z : Space n × ℝ) :
    depth o v (slant o v z)=z.2 := by
  simp [depth,slant,across,prepend,mul_div_cancel_right₀ _ d]

theorem straighten_slant (o : Space (n+1)) (d : v 0≠0) (z : Space n × ℝ) :
    straighten o v (slant o v z)=z := by
  rw [straighten,depth_slant o d]
  have e : slant o v z-o-z.2 • v=prepend (z.1,0) := by
    unfold slant across;abel
  rw [e,prepend,Fin.tail_cons]

theorem slant_straighten (o : Space (n+1)) (d : v 0≠0) (y : Space (n+1)) :
    slant o v (straighten o v y)=y := by
  have e : prepend (Fin.tail (y-o-depth o v y • v),0)=y-o-depth o v y • v := by
    have k : (y-o-depth o v y • v) 0=0 := by
      simp [depth,div_mul_cancel₀ _ d]
    exact (show Fin.cons 0 (Fin.tail (y-o-depth o v y • v))=y-o-depth o v y • v from by
      conv_lhs => arg 1;rw [←k]
      exact Fin.cons_self_tail _)
  simp only [slant,across,straighten,e]
  abel

theorem straighten_zero (o v : Space (n+1)) : straighten o v o=0 := by
  simp [straighten,depth];rfl

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {n : ℕ} {o v y : Space (n+1)} {j : Fin (n+1)}
    {F : Set (Space (n+1) → ℝ)} {r : ℝ}

theorem slant_model (i : F.Finite) (w : ∀ f∈F,AnalyticAt ℝ f o) :
    ∃ v : Space (n+1),(∀ j,v j≠0) ∧ Descent F (slant o v) := by
  obtain ⟨v,b,h⟩ := transverse i w
  refine ⟨v,b,descend i ?_⟩
  intro f k
  have a : AnalyticAt ℝ f (slant o v 0) := by rw [slant_zero];exact w f k
  have t : Tendsto (slant o v) (𝓝 0) (𝓝 o) := by
    simpa only [slant_zero] using (slant_smooth o v).continuous.tendsto 0
  apply model (a.comp (slant_smooth o v).contDiffAt.analyticAt)
  intro d
  simp only [Function.comp_apply,slant,across_zero] at d
  exact t.eventually (h f k d)

theorem slant_inj (o : Space (n+1)) (d : v 0≠0) : Function.Injective (slant o v) :=
  Function.LeftInverse.injective (g:=straighten o v) (straighten_slant o d)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {n : ℕ} {o v y : Space (n+1)} {j : Fin (n+1)}
    {F : Set (Space (n+1) → ℝ)} {r : ℝ}

open Polynomial

/-- A coordinate threshold is a linear polynomial in the new
vertical variable. -/
def plane (o v : Space (n+1)) (j : Fin (n+1)) (a : ℝ) (x : Space n) :=
  C (across o x j-a)+C (v j)*X

theorem plane_family (o v : Space (n+1)) (j : Fin (n+1)) (a : ℝ) (x : Space n) :
    Family x (plane o v j a) := by
  have c : ContDiff ℝ ω (fun z => across o z j-a) :=
    ((contDiff_apply ℝ ℝ j).comp (across_smooth o)).sub contDiff_const
  exact (scalar_family c.contDiffAt.analyticAt).add (const_family _)

theorem plane_ne (o : Space (n+1)) (h : v j≠0) (a : ℝ) (x : Space n) :
    plane o v j a x≠0 := by
  intro e
  apply h
  simpa [plane] using congrArg (fun p : Polynomial ℝ => p.coeff 1) e

theorem plane_value (o v : Space (n+1)) (j : Fin (n+1)) (a : ℝ) :
    evalAt (plane o v j a) = fun z => slant o v z j-a := by
  funext z
  simp [evalAt,plane,slant];ring

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.across_smooth
#print axioms ClosedSimilarity.Preparation.slant_smooth
#print axioms ClosedSimilarity.Preparation.straighten_smooth
#print axioms ClosedSimilarity.Preparation.slant_zero
#print axioms ClosedSimilarity.Preparation.depth_slant
#print axioms ClosedSimilarity.Preparation.straighten_slant
#print axioms ClosedSimilarity.Preparation.slant_straighten
#print axioms ClosedSimilarity.Preparation.straighten_zero
#print axioms ClosedSimilarity.Preparation.slant_model
#print axioms ClosedSimilarity.Preparation.slant_inj
#print axioms ClosedSimilarity.Preparation.plane_family
#print axioms ClosedSimilarity.Preparation.plane_ne
#print axioms ClosedSimilarity.Preparation.plane_value
