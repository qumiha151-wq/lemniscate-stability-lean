import SolitonClassification.RegularWronskian
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ClosedSimilarity.IntrinsicRecognition

def threeRows (f g h : ℝ→ℝ) (i j l : ℕ) (s : ℝ) : ℝ :=
  iteratedDeriv i f s*(iteratedDeriv j g s*iteratedDeriv l h s-iteratedDeriv l g s*iteratedDeriv j h s)-
  iteratedDeriv i g s*(iteratedDeriv j f s*iteratedDeriv l h s-iteratedDeriv l f s*iteratedDeriv j h s)+
  iteratedDeriv i h s*(iteratedDeriv j f s*iteratedDeriv l g s-iteratedDeriv l f s*iteratedDeriv j g s)

theorem linear_derivatives {f g h : ℝ→ℝ} {A B s : ℝ}
    (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g)
    (law : h=ᶠ[𝓝 s] fun x=>A*f x+B*g x) (n : ℕ) :
    iteratedDeriv n h s=A*iteratedDeriv n f s+B*iteratedDeriv n g s := by
  have hn : (n:ℕ∞ω)≤∞ := WithTop.coe_le_coe.mpr le_top
  rw [law.iteratedDeriv_eq n]
  change iteratedDeriv n ((fun x=>A*f x)+(fun x=>B*g x)) s=_
  rw [iteratedDeriv_add (f:=fun x=>A*f x) (g:=fun x=>B*g x)
    ((contDiffAt_const.mul df.contDiffAt).of_le hn) ((contDiffAt_const.mul dg.contDiffAt).of_le hn)]
  simp

private theorem vanish_split {U : Set ℝ} (op : IsOpen U) {D C : ℝ→ℝ}
    (ct : Continuous C) (off : ∀x∈U,D x≠0→C x=0)
    (inside : ∀x∈U,(∀ᶠ y in 𝓝 x,D y=0)→C x=0) (x : ℝ) (hx : x∈U) : C x=0 := by
  by_contra nz
  apply nz (inside x hx ?_)
  filter_upwards [op.mem_nhds hx,ct.continuousAt.eventually_ne nz] with y hy hc
  by_contra h
  exact hc (off y hy h)

/-- For smooth real columns, vanishing of the ordinary Wronskian makes
every determinant of three derivative rows vanish, even at degenerate points. -/
theorem all_three_rows_zero {f g h : ℝ→ℝ}
    (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g) (dh : ContDiff ℝ ∞ h)
    (W : ∀s,wronskian f g h s=0) (i j l : ℕ) (s : ℝ) : threeRows f g h i j l s=0 := by
  have hn (n : ℕ) : (n:ℕ∞ω)≤∞ := WithTop.coe_le_coe.mpr le_top
  have cf (n : ℕ) := df.continuous_iteratedDeriv n (hn n)
  have cg (n : ℕ) := dg.continuous_iteratedDeriv n (hn n)
  have ch (n : ℕ) := dh.continuous_iteratedDeriv n (hn n)
  have ct : Continuous (threeRows f g h i j l) := by unfold threeRows; fun_prop
  have dg1 : Differentiable ℝ g := dg.differentiable (by simp)
  have df1 : Differentiable ℝ f := df.differentiable (by simp)
  have dh1 : Differentiable ℝ h := dh.differentiable (by simp)
  have ht : ((1:ℕ):ℕ∞ω)<∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 1)
  have df2 : Differentiable ℝ (deriv f) := by simpa only [iteratedDeriv_one] using df.differentiable_iteratedDeriv 1 ht
  have dg2 : Differentiable ℝ (deriv g) := by simpa only [iteratedDeriv_one] using dg.differentiable_iteratedDeriv 1 ht
  have dh2 : Differentiable ℝ (deriv h) := by simpa only [iteratedDeriv_one] using dh.differentiable_iteratedDeriv 1 ht
  have cm : Continuous (minor f g) := (df.continuous.mul dg2.continuous).sub (df2.continuous.mul dg.continuous)
  apply vanish_split (U:=univ) isOpen_univ (D:=minor f g) ct _ _ s (mem_univ s)
  · intro z _ nz
    obtain ⟨x,y,hz,sub⟩ := (cm.continuousAt.eventually_ne nz).exists_Ioo_subset
    have fit:=regular_interval hz df1.differentiableOn dg1.differentiableOn dh1.differentiableOn
      df2.differentiableOn dg2.differentiableOn dh2.differentiableOn (fun t ht=>sub ht) (fun t _=>W t)
    have law : h=ᶠ[𝓝 z] fun t=>fitA f g h z*f t+fitB f g h z*g t := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
      exact fit t ht
    unfold threeRows
    rw [linear_derivatives df dg law i,linear_derivatives df dg law j,linear_derivatives df dg law l]
    ring
  · intro z _ mz
    let U := interior {t | minor f g t=0}
    have hu : z∈U := mem_interior_iff_mem_nhds.mpr mz
    apply vanish_split (U:=U) isOpen_interior (D:=f) ct _ _ z hu
    · intro w hw fn
      have ms : ∀ᶠ t in 𝓝 w, minor f g t=0 := mem_interior_iff_mem_nhds.mp hw
      obtain ⟨x,y,hw',hs⟩ := (ms.and (df.continuous.continuousAt.eventually_ne fn)).exists_Ioo_subset
      let ratio := fun t=>g t/f t
      have dr (t) (ht : t∈Ioo x y) : HasDerivAt ratio 0 t := by
        have ⟨zero,nz⟩ := hs ht
        apply ((dg1 t).hasDerivAt.div (df1 t).hasDerivAt nz).congr_deriv
        dsimp only [minor] at zero
        rw [show deriv g t*f t-g t*deriv f t=0 by linarith only [zero],zero_div]
      have ratio_eq (t) (ht : t∈Ioo x y) : ratio t=ratio w :=
        isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo x y).isPreconnected
          (fun u hu=>(dr u hu).differentiableAt.differentiableWithinAt) (fun u hu=>(dr u hu).deriv) ht hw'
      have law : g=ᶠ[𝓝 w] fun t=>ratio w*f t := by
        filter_upwards [isOpen_Ioo.mem_nhds hw'] with t ht
        exact (div_eq_iff (hs ht).2).mp (ratio_eq t ht)
      have d (n : ℕ) := (law.iteratedDeriv_eq n).trans (iteratedDeriv_const_mul_field _ _)
      unfold threeRows
      rw [d i,d j,d l]
      ring
    · intro w _ fz
      have law : f=ᶠ[𝓝 w] fun t=>0*f t := fz.mono (fun t ht=>by simp [ht])
      have d (n : ℕ) := (law.iteratedDeriv_eq n).trans (iteratedDeriv_const_mul_field _ _)
      unfold threeRows
      rw [d i,d j,d l]
      ring

#print axioms all_three_rows_zero
end ClosedSimilarity.IntrinsicRecognition
