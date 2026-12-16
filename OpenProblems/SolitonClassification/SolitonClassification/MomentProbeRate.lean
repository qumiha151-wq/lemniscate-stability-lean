import SolitonClassification.MomentCycle

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {f g j : ℝ → ℝ} {E : ℝ}

theorem low_rate (b : ∀ t, |f t| ≤ E)
    (d : ∀ t, HasDerivAt f (g t) t) (t : ℝ) {h : ℝ} (a : 0<h) :
    ∃ u∈Ioo t (t+h), |g u| *h≤2*E := by
  have c := continuous_iff_continuousAt.mpr fun s => (d s).continuousAt
  obtain ⟨u,hu,v⟩ := exists_hasDerivAt_eq_slope f g
    (show t<t+h by linarith) c.continuousOn (fun s _ => d s)
  rw [add_sub_cancel_left,eq_div_iff a.ne'] at v
  refine ⟨u,hu,?_⟩
  rw [←abs_of_pos a,←abs_mul]
  have z := (abs_sub _ _).trans (add_le_add (b (t+h)) (b t))
  rw [←v] at z
  linarith

/-- A nearby second derivative can be estimated from function values,
without uniform control of the first derivative. -/
theorem low_second (b : ∀ t, |f t| ≤ E) (p : 0<E)
    (d : ∀ t, HasDerivAt f (g t) t) (e : ∀ t, HasDerivAt g (j t) t) (t : ℝ) :
    ∃ u, |u-t| *E ≤ 1/4 ∧ |j u|≤576*E^3 := by
  let h := 1/(12*E)
  have a : 0<h := by unfold h; positivity
  obtain ⟨x,hx,X⟩ := low_rate b d t a
  obtain ⟨y,hy,Y⟩ := low_rate b d (t+2*h) a
  obtain ⟨l,r⟩ := hx
  obtain ⟨m,n⟩ := hy
  have k : x<y := by linarith
  have c := continuous_iff_continuousAt.mpr fun s => (e s).continuousAt
  obtain ⟨u,⟨i,o⟩,v⟩ := exists_hasDerivAt_eq_slope g j k c.continuousOn (fun s _ => e s)
  have z : h*E=1/12 := by unfold h;field_simp
  refine ⟨u,?_,?_⟩
  · rw [abs_of_pos (show 0<u-t by linarith)]
    linarith only [z,mul_le_mul_of_nonneg_right (show u-t≤3*h by linarith) p.le]
  · rw [eq_div_iff (sub_pos.mpr k).ne'] at v
    have w := abs_sub (g y) (g x)
    rw [←v,abs_mul,abs_of_pos (sub_pos.mpr k)] at w
    have q := (mul_le_mul_of_nonneg_left (show h≤y-x by linarith) (abs_nonneg (j u))).trans w
    apply le_of_mul_le_mul_right _ (pow_pos a 2)
    have w' : 576*E^3*h^2=4*E := by unfold h; field_simp;ring
    rw [w']
    linarith only [X,Y,mul_le_mul_of_nonneg_right q a.le]

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.low_rate
#print axioms ClosedSimilarity.ShapeMoments.low_second
