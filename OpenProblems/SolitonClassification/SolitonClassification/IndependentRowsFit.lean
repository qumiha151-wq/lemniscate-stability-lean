import SolitonClassification.WronskianMinors

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ClosedSimilarity.IntrinsicRecognition

def rowMinor (f g : ℝ→ℝ) (i j : ℕ) (s : ℝ) :=
  iteratedDeriv i f s*iteratedDeriv j g s-iteratedDeriv j f s*iteratedDeriv i g s

/-- Two independent derivative rows anywhere on a smooth Wronskian-zero
triple force a constant linear fit of the original functions in that germ. -/
theorem independent_rows_fit {f g h : ℝ→ℝ} (df : ContDiff ℝ ∞ f)
    (dg : ContDiff ℝ ∞ g) (dh : ContDiff ℝ ∞ h) (W : ∀s,wronskian f g h s=0)
    {i j : ℕ} {s : ℝ} (nz : rowMinor f g i j s≠0) :
    ∃ A B : ℝ, h=ᶠ[𝓝 s] fun x=>A*f x+B*g x := by
  have ht (n : ℕ) : (n:ℕ∞ω)<∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)
  have dm {u v : ℝ→ℝ} (du : ContDiff ℝ ∞ u) (dv : ContDiff ℝ ∞ v) :
      Differentiable ℝ (rowMinor u v i j) :=
    ((du.differentiable_iteratedDeriv i (ht i)).mul (dv.differentiable_iteratedDeriv j (ht j))).sub
    ((du.differentiable_iteratedDeriv j (ht j)).mul (dv.differentiable_iteratedDeriv i (ht i)))
  obtain ⟨x,y,hs,sub⟩:=((dm df dg).continuous.continuousAt.eventually_ne nz).exists_Ioo_subset
  let A := fun t=>rowMinor h g i j t/rowMinor f g i j t
  let B := fun t=>rowMinor f h i j t/rowMinor f g i j t
  have fit (n : ℕ) (t : ℝ) (ht' : t∈Ioo x y) :
      iteratedDeriv n h t=A t*iteratedDeriv n f t+B t*iteratedDeriv n g t := by
    have tri:=all_three_rows_zero df dg dh W i j n t
    dsimp only [A,B]
    field_simp [show rowMinor f g i j t≠0 from sub ht']
    dsimp only [rowMinor,threeRows] at *
    linear_combination tri
  have rates (t : ℝ) (ht' : t∈Ioo x y) : HasDerivAt A 0 t ∧ HasDerivAt B 0 t := by
    have den : rowMinor f g i j t≠0 := sub ht'
    have da : HasDerivAt A (deriv A t) t := ((dm dh dg t).div (dm df dg t) den).hasDerivAt
    have db : HasDerivAt B (deriv B t) t := ((dm df dh t).div (dm df dg t) den).hasDerivAt
    have step (u : ℝ→ℝ) (sm : ContDiff ℝ ∞ u) (n : ℕ) :
        HasDerivAt (iteratedDeriv n u) (iteratedDeriv (n+1) u t) t := by
      rw [iteratedDeriv_succ]
      exact (sm.differentiable_iteratedDeriv n (ht n) t).hasDerivAt
    have vanish (n : ℕ) : deriv A t*iteratedDeriv n f t+deriv B t*iteratedDeriv n g t=0 := by
      have law : iteratedDeriv n h=ᶠ[𝓝 t] fun z=>A z*iteratedDeriv n f z+B z*iteratedDeriv n g z := by
        filter_upwards [isOpen_Ioo.mem_nhds ht'] with z hz
        exact fit n z hz
      have d := ((da.mul (step f df n)).add (db.mul (step g dg n))).congr_of_eventuallyEq law
      have eqn:=(step h dh n).unique d
      linarith only [eqn,fit (n+1) t ht']
    have ia : deriv A t*rowMinor f g i j t=0 := by
      unfold rowMinor
      linear_combination iteratedDeriv j g t * vanish i - iteratedDeriv i g t * vanish j
    have ib : deriv B t*rowMinor f g i j t=0 := by
      unfold rowMinor
      linear_combination iteratedDeriv i f t * vanish j - iteratedDeriv j f t * vanish i
    exact ⟨(mul_eq_zero.mp ia).resolve_right den ▸ da,(mul_eq_zero.mp ib).resolve_right den ▸ db⟩
  refine ⟨A s,B s,?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t htx
  have ac:=isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo x y).isPreconnected
    (fun r hr=>(rates r hr).1.differentiableAt.differentiableWithinAt) (fun r hr=>(rates r hr).1.deriv) htx hs
  have bc:=isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo x y).isPreconnected
    (fun r hr=>(rates r hr).2.differentiableAt.differentiableWithinAt) (fun r hr=>(rates r hr).2.deriv) htx hs
  simpa only [iteratedDeriv_zero,ac,bc] using fit 0 t htx

#print axioms independent_rows_fit
end ClosedSimilarity.IntrinsicRecognition
