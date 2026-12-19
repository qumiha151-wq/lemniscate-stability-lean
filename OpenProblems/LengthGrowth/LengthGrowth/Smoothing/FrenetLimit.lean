import LengthGrowth.Smoothing.FrenetForms

/-! # Lifting arclength convergence to the original plane curve -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LengthGrowth.Smoothing


theorem scalar_match {u v : Family} (a : u.Controlled) (b : v.Controlled)
    (lim : Tendsto ((u.diff v).energy 0) atTop (𝓝 0)) (i : ℕ) :
    Match (u.scalar i) (v.scalar i) := by
  constructor
  · have m := (u.diff v).smooth_limit (u.diff_controlled v a b) lim i
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε ep
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp m ε ep] with t ht
    intro x hx
    simpa only [dist_zero_left,Pi.sub_apply,Family.diff,Family.scalar,
      ←Complex.ofReal_sub,Complex.norm_real] using ht x hx
  obtain ⟨M,m,hm⟩ := u.sup_bounds a i
  obtain ⟨N,n,hn⟩ := v.sup_bounds b i
  refine ⟨max M N,lt_max_of_lt_left m,?_⟩
  filter_upwards [hm,hn] with t ht kt
  intro x hx
  simp only [Family.scalar,Complex.norm_real,Real.norm_eq_abs]
  exact ⟨(ht x hx).trans (le_max_left ..),(kt x hx).trans (le_max_right ..)⟩

theorem Pair.matched {p q : Frame} {F G : PlaneField} (a : Pair p q F G)
    (m : ∀ i : ℕ,Match (p.k.scalar i) (q.k.scalar i)) (t : Close p.T q.T) : Match F G := by
  induction a with
  | coeff i => exact m i
  | tangent =>
    exact ⟨t,1,one_pos,Eventually.of_forall (fun s x _ => ⟨(p.norm s x).le,(q.norm s x).le⟩)⟩
  | fixed z => exact Match.same _
  | sum _ _ ih jh => exact ih.add jh
  | prod _ _ ih jh => exact ih.mul jh

theorem tangent_limit (p q : Frame) (a : p.k.Controlled) (b : q.k.Controlled)
    (lim : Tendsto ((p.k.diff q.k).energy 0) atTop (𝓝 0)) (t : Close p.T q.T) (i : ℕ) :
    Close (fun s => iteratedDeriv i (p.T s)) (fun s => iteratedDeriv i (q.T s)) :=
  ((Pair.iterate (Pair.tangent (p:=p) (q:=q)) i).matched (scalar_match a b lim) t).close

theorem curve_limit (p q : Frame) (a : p.k.Controlled) (b : q.k.Controlled)
    (lim : Tendsto ((p.k.diff q.k).energy 0) atTop (𝓝 0)) (t : Close p.T q.T)
    {F G : PlaneField} (f : dx F=p.T) (g : dx G=q.T) (pos : Close F G) (i : ℕ) :
    Close (fun s => iteratedDeriv i (F s)) (fun s => iteratedDeriv i (G s)) := by
  cases i with
  | zero => simpa only [iteratedDeriv_zero] using pos
  | succ i =>
    have l := tangent_limit p q a b lim t i
    rw [←f,←g] at l
    simp only [iteratedDeriv_succ']
    exact l

/-- A practical criterion with no independent bound on the curvature
derivatives of the evolving immersion. -/
theorem smooth_curve (c : ForwardImmersion) (hf : c.IsNormalFEF)
    (p q : Frame) (pk : p.k=Family.ofCurve c) (b : q.k.Controlled)
    (lim : Tendsto ((p.k.diff q.k).energy 0) atTop (𝓝 0)) (t : Close p.T q.T)
    {F G : PlaneField} (f : dx F=p.T) (g : dx G=q.T) (pos : Close F G) (i : ℕ) :
    Close (fun s => iteratedDeriv i (F s)) (fun s => iteratedDeriv i (G s)) := by
  have h : p.k.Controlled := by
    rw [pk] at lim ⊢
    obtain ⟨B,cap⟩ := bending_of_comparison c _ b lim
    exact Family.curve_controlled c hf cap
  exact curve_limit p q h b lim t f g pos i

end LengthGrowth.Smoothing

#print axioms LengthGrowth.Smoothing.smooth_curve
#print axioms LengthGrowth.Smoothing.tangent_limit
