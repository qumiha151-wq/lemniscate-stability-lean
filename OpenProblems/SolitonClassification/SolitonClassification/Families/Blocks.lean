import SolitonClassification.Families.ZeroSets

/-! # Analytic parameters with linear inverse -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

abbrev Space (n : ℕ) := Fin n → ℝ

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {n : ℕ}

/-- Free parameters range over an open subset of a Euclidean space.
A linear readout recovers them exactly. Dimension zero is permitted. -/
def Block (n : ℕ) (s : Set E) : Prop :=
  ∃ (d : ℕ) (_ : d ≤ n) (V : Set (Space d)) (f : Space d → E) (p : E →L[ℝ] Space d),
    IsOpen V ∧ AnalyticOnNhd ℝ f V ∧ (∀ x ∈ V,p (f x)=x) ∧ f '' V=s

abbrev Atlas (n : ℕ) (s : Set E) := Split (Block n) s

theorem Block.mono {m : ℕ} (w : Block n s) (i : n ≤ m) : Block m s := by
  obtain ⟨d,h,y,l,k,e⟩ := w
  exact ⟨d,h.trans i,y,l,k,e⟩

theorem Atlas.mono {m : ℕ} (w : Atlas n s) (i : n ≤ m) : Atlas m s :=
  Assembly.mono w (fun _ _ z => z.mono i)

theorem open_block [FiniteDimensional ℝ E] (o : IsOpen s)
    (i : Module.finrank ℝ E ≤ n) : Block n s := by
  let d := Module.finrank ℝ E
  let a : E ≃L[ℝ] Space d :=
    ContinuousLinearEquiv.ofFinrankEq (by unfold Space;rw [Module.finrank_pi,Fintype.card_fin])
  refine ⟨d,i,a '' s,a.symm,a.toContinuousLinearMap,a.toHomeomorph.isOpenMap s o,
    fun x _ => a.symm.analyticAt x,fun x _ => a.apply_symm_apply x,?_⟩
  rw [Set.image_image];simp

theorem Block.transport {U : Set E} {f : E → F} {p : F →L[ℝ] E}
    (w : Block n s) (e : s ⊆ U) (an : AnalyticOnNhd ℝ f U)
    (k : ∀ x∈U,p (f x)=x) : Block n (f '' s) := by
  obtain ⟨d,h,V,g,q,o,y,l,rfl⟩ := w
  have j (x) (m : x∈V) := e (show g x ∈ g '' V from ⟨x,m,rfl⟩)
  refine ⟨d,h,V,f ∘ g,q.comp p,o,an.comp y j,?_,(Set.image_image f g V).symm⟩
  intro x hx
  rw [ContinuousLinearMap.comp_apply,Function.comp_apply,k _ (j x hx),l x hx]

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s V : Set E} {n : ℕ}

theorem Atlas.transport {f : E → F} {p : F →L[ℝ] E}
    (w : Atlas n s) (e : s ⊆ V) (an : AnalyticOnNhd ℝ f V)
    (k : ∀ x∈V,p (f x)=x) : Atlas n (f '' s) := by
  have i : InjOn f s := by
    intro x hx y hy j
    exact (k x (e hx)).symm.trans ((congrArg p j).trans (k y (e hy)))
  exact w.image i (fun _ sub q => q.transport (sub.trans e) an k)

/-- Pull an analytic equation back to a chart and transport its
parametrization back up. -/
theorem project {t : Set F} {f : E → F} {p : F →L[ℝ] E}
    (o : IsOpen V) (an : AnalyticOnNhd ℝ f V) (k : ∀ x∈V,p (f x)=x)
    (e : t ⊆ f '' V) (h : Cut t)
    (ih : ∀ a : Set E,Cut a → Atlas n a) : Atlas n t := by
  have b : f '' {x | x∈V ∧ f x∈t}=t := by
    ext y;constructor
    · rintro ⟨x,hx,rfl⟩;exact hx.2
    · intro j;obtain ⟨x,hx,rfl⟩ := e j;exact ⟨x,⟨hx,j⟩,rfl⟩
  rw [←b];exact (ih _ (h.pull o an)).transport (fun _ u => u.1) an k

theorem invert [FiniteDimensional ℝ E] {f : E → E} {x : E}
    (h : AnalyticAt ℝ f x) (d : HasFDerivAt f (ContinuousLinearMap.id ℝ E) x) :
    ∃ g : E → E, AnalyticAt ℝ g (f x) ∧ (∀ᶠ y in 𝓝 x,g (f y)=y) ∧
      (∀ᶠ y in 𝓝 (f x),f (g y)=y) := by
  let _ := FiniteDimensional.complete ℝ E
  have a : ContDiffAt ℝ ω f x := h.contDiffAt
  have b : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).toContinuousLinearMap x := d
  have i : (ω : ℕ∞ω) ≠ 0 := by simp
  exact ⟨a.localInverse b i,(a.to_localInverse b i).analyticAt,
    (a.hasStrictFDerivAt' b i).eventually_left_inverse,
    (a.hasStrictFDerivAt' b i).eventually_right_inverse⟩

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {h : E → ℝ} {a : E →L[ℝ] ℝ} {x w : E}

/-- Replace the coordinate measured by the differential by the function
itself. At the base point the change of coordinates is tangent to the identity. -/
theorem slice_inverse (b : AnalyticAt ℝ h x) (d : HasFDerivAt h a x)
    (z : h x=0) (r : a w=1) :
    ∃ g : E → E, AnalyticAt ℝ g (x-a x • w) ∧
      (∀ᶠ y in 𝓝 x,h y=0 → g (y-a y • w)=y) ∧
      (∀ᶠ y in 𝓝 (x-a x • w),h (g y)=a y ∧
        g y-a (g y) • w=y-a y • w) := by
  let f (y : E) := y+(h y-a y) • w
  have af : AnalyticAt ℝ f x :=
    analyticAt_id.add ((b.sub (a.analyticAt x)).smul (analyticAt_const (v:=w)))
  have df : HasFDerivAt f (ContinuousLinearMap.id ℝ E) x := by
    apply ((hasFDerivAt_id (𝕜:=ℝ) x).add ((d.sub a.hasFDerivAt).smul_const w)).congr_fderiv
    ext y;simp
  have j (y : E) (i : h y=0) : f y=y-a y • w := by
    unfold f;rw [i,zero_sub,neg_smul,sub_eq_add_neg]
  obtain ⟨g,A,B,C⟩ := invert af df
  rw [j x z] at A C
  refine ⟨g,A,?_,?_⟩
  · filter_upwards [B] with y hy k
    rwa [←j y k]
  · filter_upwards [C] with y hy
    have p : a y=h (g y) := by
      calc
        _ = a (f (g y)) := congrArg a hy.symm
        _ = _ := by unfold f;rw [map_add,map_smul,r,smul_eq_mul];ring
    refine ⟨p.symm,?_⟩
    rw [p,show y-h (g y) • w=f (g y)-h (g y) • w by rw [hy]]
    unfold f;rw [sub_smul];abel

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.open_block
#print axioms ClosedSimilarity.Families.Block.transport
#print axioms ClosedSimilarity.Families.project
#print axioms ClosedSimilarity.Families.invert
#print axioms ClosedSimilarity.Families.slice_inverse
