import SolitonClassification.Limits.CircularKernel

/-! # One fast cycle is uniquely pinned by dilation and a common stress value -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

theorem single_unique {r : ℕ → ℝ} {f g : ℕ → ℝ → State} {q : ℝ}
    (h : Tendsto r atTop atTop) (j : q^2=3*γ)
    (x : Near f (circle q)) (y : Near g (circle q))
    (a : ∀ n, Trajectory (r n) (f n)) (b : ∀ n, Trajectory (r n) (g n))
    (u : ∀ n, Function.Periodic (f n) (tick (r n)))
    (v : ∀ n, Function.Periodic (g n) (tick (r n)))
    (i : ∀ n, A (f n 0)=A (g n 0))
    (k : ∀ n, ∃ t, W (f n t)=W (g n t)) : ∀ᶠ n in atTop, f n=g n := by
  by_contra e
  obtain ⟨φ,s,p⟩ := extraction_of_frequently_atTop (not_eventually.mp e)
  choose c _ l m using fun n => normalize_peak (tick_pos (a (φ n)).positive)
    (a _).continuous (b _).continuous (u _) (v _) (p n)
  have z : Pair (r ∘ φ) c (f ∘ φ) (g ∘ φ) (circle q) :=
    ⟨h.comp s.tendsto_atTop,zero_lt_one,fun n => a _,fun n => b _,x.comp s,y.comp s,l⟩
  obtain ⟨d,w,o,ψ,_,t⟩ := z.kernel (fun n => u _) (fun n => v _) (fun n => by
    obtain ⟨t,_,q⟩ := m n
    exact ⟨t,q⟩)
  have D : A d=0 := by
    have C : Continuous A := by unfold A;fun_prop
    refine tendsto_nhds_unique ((C.tendsto _).comp (t (fun _ => 0)))
      (tendsto_const_nhds.congr fun n => ?_)
    change 0=c (ψ n) • (A (f (φ (ψ n)) 0)-A (g _ 0))
    rw [i,sub_self,smul_zero]
  have E : W d=0 := by
    choose T e using k
    have C : Continuous W := by unfold W;fun_prop
    refine tendsto_nhds_unique ((C.tendsto _).comp (t (T ∘ φ ∘ ψ)))
      (tendsto_const_nhds.congr fun n => ?_)
    change 0=c (ψ n) • (W (f (φ (ψ n)) (T _))-W (g _ (T _)))
    rw [Function.comp_apply,e,sub_self,smul_zero]
  rw [circular_kernel j o D E,norm_zero] at w
  exact zero_ne_one w

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.single_unique
