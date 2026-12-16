import SolitonClassification.ArcIntersection
import SolitonClassification.ArcMatch
import SolitonClassification.ArcIsometry

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images

def sign (j : Bool) : ℝ := if j then -1 else 1

theorem sign_ne (j : Bool) : sign j≠0 := by cases j <;> norm_num [sign]

variable {z w : ℝ → ℂ} {a b L M : ℝ} {p q : ℂ} {k l : ℝ → ℝ}

theorem Regular.transformed (d : Regular z a) (j : Bool) (u : p≠0) (q : ℂ) :
    Regular (sim j p q ∘ z) (‖p‖*a) := by
  cases j
  · exact d.similarity u q
  · exact d.reflect.similarity u q

theorem Turns.transformed (f : Turns z k) (d : Regular z a) (j : Bool) (p q : ℂ) :
    Turns (sim j p q ∘ z) (fun t => sign j*k t) := by
  cases j
  · simp only [sign,Bool.false_eq_true,↓reduceIte,one_mul]
    exact f.similarity d p q
  · simp only [sign,↓reduceIte,neg_one_mul]
    exact (f.reflect d).similarity d.reflect p q

def RelatedRates (k l : ℝ → ℝ) :=
  ∃ (j : Bool) (s r : ℝ), r≠0 ∧ ∀ t, l t=r*(sign j*k (s+r*t))

theorem related_rates (d : Regular z a) (e : Regular w b)
    (f : Turns z k) (g : Turns w l)
    (h : Function.Periodic z L) (i : Function.Periodic w M) (u : 0<L) (v : 0<M) :
    Related (Set.range z) (Set.range w) ↔ RelatedRates k l := by
  constructor
  · rintro ⟨j,p,q,ne,wq⟩
    rw [←Set.range_comp] at wq
    have c := d.transformed j ne q
    have a : Function.Periodic (sim j p q ∘ z) L :=
      fun t => congrArg (sim j p q) (h t)
    have k₀ : (Set.range (sim j p q ∘ z) ∩ Set.range w).Infinite := by
      rw [←wq,inter_self]
      exact infinite_image e
    obtain ⟨s,r,hr,t⟩ := infinite_overlap c e a i u v k₀
    have nz : r≠0 := abs_pos.mp (hr.symm ▸ div_pos e.pos c.pos)
    have m := (f.transformed d j p q).labelled c s r
    rw [←t] at m
    exact ⟨j,s,r,nz,fun x => congrFun (e.identified g m) x⟩
  · rintro ⟨j,s,r,nz,t⟩
    have c := d.transformed j one_ne_zero 0
    have q := (f.transformed d j 1 0).labelled c s r
    change Turns _ (fun x => r*(sign j*k (s+r*x))) at q
    rw [←funext t] at q
    obtain ⟨p,b,ne,e₁⟩ := same_turns (c.labelled s nz) e q g
    refine ⟨j,p,b,ne,?_⟩
    have eq : w=(sim j p b ∘ z) ∘ label s r := by
      rw [e₁]
      funext x
      simp only [Function.comp_apply,sim,hom,one_mul,add_zero]
    rw [←Set.range_comp]
    exact (same_range nz eq).symm

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Regular.transformed
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Turns.transformed
#print axioms ClosedSimilarity.ShapeMoments.Shooting.related_rates
