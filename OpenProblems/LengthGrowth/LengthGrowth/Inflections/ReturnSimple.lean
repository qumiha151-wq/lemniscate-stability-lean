import LengthGrowth.Inflections.ReturnArc

/-! # Simplicity at the zeros of the full reflected period -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

variable {A B : ℝ} {f g q : ℝ → ℝ}

theorem ArcRoots.folded_regular (h : ArcRoots f 0 2) {x : ℝ}
    (i : x ∈ Ico (0:ℝ) 4) (e : folded f x = 0) : deriv (folded f) x ≠ 0 := by
  rcases le_total x 2 with u|u
  · have j : x ∈ Icc (0:ℝ) 2 := ⟨i.1,u⟩
    obtain ⟨k,r⟩ := h.regular x j ((folded_left j).symm.trans e)
    have a : folded f =ᶠ[𝓝 x] f := by
      filter_upwards [Ioo_mem_nhds k.1 k.2] with y iy
      exact folded_left ⟨iy.1.le,iy.2.le⟩
    rwa [a.deriv_eq]
  have j : x ∈ Ico (2:ℝ) 4 := ⟨u,i.2⟩
  obtain ⟨k,r⟩ := h.regular (4-x) ⟨by linarith [i.2],by linarith⟩
    ((folded_right j).symm.trans e)
  have a : folded f =ᶠ[𝓝 x] fun t => f (4-t) := by
    filter_upwards [Ioo_mem_nhds (show 2 < x by linarith [k.2]) i.2] with y iy
    exact folded_right ⟨iy.1.le,iy.2⟩
  rw [a.deriv_eq,((differentiableAt_of_deriv_ne_zero r).hasDerivAt.comp_const_sub 4 x).deriv]
  exact neg_ne_zero.mpr r

theorem periodic_regular (v : Function.Periodic f 4)
    (h : ∀ x ∈ Ico (0:ℝ) 4, f x = 0 → deriv f x ≠ 0) :
    ∀ x, f x = 0 → deriv f x ≠ 0 := by
  intro x e
  have p : (0:ℝ) < 4 := by norm_num
  let n := toIcoDiv p 0 x
  have i : x - n • (4:ℝ) ∈ Ico (0:ℝ) 4 := by
    simpa only [toIcoMod,n,zero_add] using toIcoMod_mem_Ico p 0 x
  have r := h _ i ((v.sub_zsmul_eq n).trans e)
  have d := (differentiableAt_of_deriv_ne_zero r).hasDerivAt.comp_sub_const x (n • (4:ℝ))
  have m : f =ᶠ[𝓝 x] fun t => f (t - n • 4) :=
    Eventually.of_forall fun _ => (v.sub_zsmul_eq n).symm
  rwa [(d.congr_of_eventuallyEq m).deriv]

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.ArcRoots.folded_regular
#print axioms LengthGrowth.Inflections.periodic_regular
