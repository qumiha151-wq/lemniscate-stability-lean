import SolitonClassification.Spiral.LeastReturn
import SolitonClassification.Mirror.ImageLift

/-! # Image intersection, handedness and the primitive return principle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
open Branch Selected.Family Selected.Family.Mirror Reflection SlowStress ShapeMoments.Shooting

/-- An arc or even an infinite set of common points suffices. The sign of
the turning number and agreement of the centers are not hypotheses. -/
theorem overlap_rates {p q : Profile} {z b : ℂ} {j : Bool} (n : z ≠ 0)
    (h : (sim j z b '' range p.X ∩ range q.X).Infinite) :
    q.a * ‖z‖^4 = p.a ∧ q.b * ‖z‖^4 = sense j*p.b := by
  have v : Regular p.X 1 := regular (Images.marked p)
  have w : Regular q.X 1 := regular (Images.marked q)
  rw [← range_comp] at h
  obtain ⟨s,r,f,e⟩ := infinite_overlap (v.transformed j n b) w
    ((Images.periodic p).comp _) (Images.periodic q) p.c.period_pos q.c.period_pos h
  rw [mul_one] at f
  have u : 0 < |r| := f.symm ▸ one_div_pos.mpr (norm_pos_iff.mpr n)
  have i : Change p q (sense j) s r := ⟨sense_sign _,abs_pos.mp u,induced n e⟩
  have k : r^4*‖z‖^4 = 1 := by
    rw [← show |r|^4=r^4 by simp [Even.pow_abs (show Even 4 by decide)],← mul_pow,
      f,one_div,inv_mul_cancel₀ (norm_ne_zero_iff.mpr n),one_pow]
  constructor
  · rw [i.dilation]
    linear_combination p.a*k
  · rw [i.rotation]
    linear_combination sense j*p.b*k

theorem reflected_finite {p : Profile} (r : p.b ≠ 0) (z b : ℂ) :
    (sim true z b '' range p.X ∩ range p.X).Finite := by
  by_cases d : z = 0
  · refine (finite_singleton b).subset ?_
    rintro _ ⟨⟨x,_,rfl⟩,_⟩
    simp [sim,d]
  by_contra h
  have e := (overlap_rates d h).2
  change p.b*‖z‖^4=(-1)*p.b at e
  apply r
  exact (mul_eq_zero.mp (show p.b*(‖z‖^4+1)=0 by linear_combination e)).resolve_right
    (by positivity)

theorem no_reflection {p : Profile} (r : p.b ≠ 0) {z b : ℂ} :
    ¬MapsImage p p true z b := by
  intro e
  have g := reflected_finite r z b
  rw [← e.2,inter_self] at g
  exact infinite_image (regular (Images.marked p)) g

end

/-! ## A rotating return produces a primitive chiral profile -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {x : PeriodicSupportProfile a b 0}
open Branch Selected.Family Selected.Family.Mirror Reflection SlowStress ShapeMoments.Shooting

def PrimitiveZero (p : Profile) :=
  ContDiff ℝ ∞ p.X ∧ p.rotation = 0 ∧ Function.Periodic p.X p.c.period ∧
    (∀ l, 0 < l → Function.Periodic p.X l → p.c.period ≤ l) ∧
    (∀ s, p.X (-s) = -p.X s) ∧ p.X 0 = 0 ∧ p.c.k 0=0 ∧
    p.X (p.c.period/2) = 0 ∧ p.c.k (p.c.period/2)=0

theorem Half.primitive (p : Half x t) (e : a^2+b^2=1 ∨ a=1)
    (f : ∀ s ∈ Ioo (0:ℝ) t, ¬ Pin x s) : PrimitiveZero (p.shape e) := by
  have zero {u : ℝ} (d : Pin x u) : (p.shape e).X u = 0 := by
    apply Complex.ext
    · rw [(p.project e _).1,d.origin]; rfl
    · rw [(p.project e _).2,d.origin]; rfl
  refine ⟨p.smooth e,p.rotation e,(p.period e t).mpr p.finish,?_,p.central e,
    zero p.start,p.start.inflection,?_,?_⟩
  · intro l n j
    have k := (p.period e (l/2)).mp (by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)])
    by_contra h
    change ¬ 2*t ≤ l at h
    exact f (l/2) ⟨by linarith only [n],by linarith only [h]⟩ k
  · change (p.shape e).X (2*t/2)=0
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
    exact zero p.finish
  · change x.k (2*t/2)=0
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
    exact p.finish.inflection

/-- Any two central inflections give a primitive profile of zero turning.
Intermediate central inflections are allowed in the input segment. -/
theorem primitive_from_return (p : Half x t) (e : a^2+b^2=1 ∨ a=1) (v : b≠0) :
    ∃ w : Profile, w.a=a ∧ w.b=b ∧ w.c.period ≤ 2*t ∧ w.c.k=x.k ∧
      PrimitiveZero w ∧ ∀ z r : ℂ, (sim true z r '' range w.X ∩ range w.X).Finite := by
  obtain ⟨s,j,h,_,g⟩ := p.first
  refine ⟨h.shape e,rfl,rfl,mul_le_mul_of_nonneg_left j (by norm_num),rfl,
    h.primitive e (h.primitive_iff.mp g),fun z r => reflected_finite ?_ z r⟩
  exact v

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.overlap_rates
#print axioms ClosedSimilarity.Limits.Spiral.reflected_finite
#print axioms ClosedSimilarity.Limits.Spiral.no_reflection
#print axioms ClosedSimilarity.Limits.Spiral.Half.primitive
#print axioms ClosedSimilarity.Limits.Spiral.primitive_from_return
