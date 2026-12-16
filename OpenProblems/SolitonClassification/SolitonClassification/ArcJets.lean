import SolitonClassification.ArcSpeed

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- A homogeneous fourth-order differential inequality.
There are no analyticity or sign assumptions. -/
structure Jet (A : ℝ) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  h : ℝ → ℝ
  k : ℝ → ℝ
  l : ℝ → ℝ
  df : ∀ s, HasDerivAt f (g s) s
  dg : ∀ s, HasDerivAt g (h s) s
  dh : ∀ s, HasDerivAt h (k s) s
  dk : ∀ s, HasDerivAt k (l s) s
  cont : Continuous l
  pos : 0<A
  law : ∀ s, |l s| ≤ 12*A^4*|f s| + 12*A^3*|g s| + 3*A^2*|h s|

theorem after_root {f g : ℝ → ℝ} {a b δ C : ℝ}
    (d : ∀ u, HasDerivAt f (g u) u) (e : ∃ u∈Icc a b, f u=0)
    (length : b-a≤δ) (nonneg : 0≤C) (cap : ∀ u∈Icc a b, |g u|≤C) :
    ∀ s∈Icc a b, |f s|≤C*δ := by
  obtain ⟨u,v,w⟩ := e
  intro s hs
  have j : uIcc u s ⊆ Icc a b := uIcc_subset_Icc v hs
  have t := control (s:=u) (t:=s) (fun x _ => d x) (fun x h => cap x (j h))
  rw [w,sub_zero] at t
  apply t.trans
  apply mul_le_mul_of_nonneg_left _ nonneg
  exact abs_le.mpr ⟨by linarith [v.2,hs.1],by linarith [v.1,hs.2]⟩

namespace Jet

variable {A a b : ℝ} (z : Jet A)

def vanish (u : ℝ) := z.f u=0 ∧ z.g u=0 ∧ z.h u=0 ∧ z.k u=0
def step (A : ℝ) := 1/(4*A)
theorem step_pos (h : 0<A) : 0<step A := by unfold step;positivity

theorem small_bound (h : 0<A) (C : ℝ) :
    12*A^4*(C*(step A)^4) + 12*A^3*(C*(step A)^3) +
      3*A^2*(C*(step A)^2) = 27/64*C := by
  unfold step
  field_simp
  ring

theorem local_zero (w : b-a≤step A)
    (r₀ : ∃ u ∈ Icc a b, z.f u=0) (r₁ : ∃ u ∈ Icc a b, z.g u=0)
    (r₂ : ∃ u ∈ Icc a b, z.h u=0) (r₃ : ∃ u ∈ Icc a b, z.k u=0) :
    ∀ u∈Icc a b, z.vanish u := by
  obtain ⟨s,p,v⟩ := isCompact_Icc.exists_isMaxOn (s:=Icc a b)
    ⟨_,r₀.choose_spec.1⟩ z.cont.abs.continuousOn
  let C := |z.l s|
  have c : 0≤C := abs_nonneg _
  have m := step_pos z.pos
  have d := after_root z.dk r₃ w c (fun _ h => v h)
  have e : ∀ u∈Icc a b, |z.h u|≤C*(step A)^2 := by
    simpa only [sq,mul_assoc] using after_root z.dh r₂ w (by positivity) d
  have f : ∀ u∈Icc a b, |z.g u|≤C*(step A)^3 := by
    simpa only [mul_assoc,←pow_succ] using
      after_root z.dg r₁ w (by positivity) e
  have g : ∀ u∈Icc a b, |z.f u|≤C*(step A)^4 := by
    simpa only [mul_assoc,←pow_succ] using after_root z.df r₀ w (by positivity) f
  have o := z.pos
  have i : C≤27/64*C := by
    rw [←small_bound o]
    exact (z.law s).trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (g s p) (by positivity))
      (mul_le_mul_of_nonneg_left (f s p) (by positivity)))
      (mul_le_mul_of_nonneg_left (e s p) (by positivity)))
  have zero : C=0 := by linarith
  intro u hu
  have d' := d u hu
  have e' := e u hu
  have f' := f u hu
  have g' := g u hu
  simp only [zero,zero_mul,abs_nonpos_iff] at d' e' f' g'
  exact ⟨g',f',e',d'⟩

end Jet

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Jet.local_zero
