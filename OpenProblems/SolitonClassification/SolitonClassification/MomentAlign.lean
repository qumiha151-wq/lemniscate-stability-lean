import SolitonClassification.MomentSlices

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

variable {c : ClosedUnitFrenetCurve} {Y : Sequence}
  {a b : ℕ → ℂ} {K : Set ℂ} {u v : ℂ}

/-- Compactness of the similarity parameters follows from tracking
two distinct points in the template, even if the parameter labels jump. -/
theorem Copies.limit (w : Copies K Y a b) (h : Close c Y) (k : K.Nontrivial) :
    ∃ (φ : ℕ → ℕ) (u v : ℂ), StrictMono φ ∧
      Tendsto (a ∘ φ) atTop (𝓝 u) ∧ Tendsto (b ∘ φ) atTop (𝓝 v) := by
  obtain ⟨p,hp,q,hq,ne⟩ := k
  obtain ⟨x,s,d⟩ := w.pull h hp
  obtain ⟨y,t,e⟩ := w.pull h hq
  obtain ⟨r,_,φ,m,l⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x:=fun n => (x n,y n)) (fun n => ⟨s n,t n⟩)
  have X := h.tends m (u:=x ∘ φ) (s:=r.1) (continuous_fst.continuousAt.tendsto.comp l)
  have Z := h.tends m (u:=y ∘ φ) (s:=r.2) (continuous_snd.continuousAt.tendsto.comp l)
  simp only [Function.comp_apply,d,e] at X Z
  let u := (pos c r.1-pos c r.2)/(p-q)
  have L : Tendsto (a ∘ φ) atTop (𝓝 u) := by
    apply ((X.sub Z).div_const (p-q)).congr'
    filter_upwards with n
    dsimp only [Function.comp_apply]
    apply (div_eq_iff (sub_ne_zero.mpr ne)).mpr
    ring
  refine ⟨φ,u,pos c r.1-u*p,m,L,?_⟩
  apply (X.sub (L.mul_const p)).congr'
  filter_upwards with n
  dsimp only [Function.comp_apply]
  ring

theorem Copies.range_eq (w : Copies K Y a b) (h : Close c Y) (k : IsCompact K)
    (A : Tendsto a atTop (𝓝 u)) (B : Tendsto b atTop (𝓝 v)) :
    Set.range (pos c)=hom u v '' K := by
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨y,t,e⟩ := w.push s
    obtain ⟨p,r,φ,m,l⟩ := k.tendsto_subseq t
    refine ⟨p,r,?_⟩
    have d := ((A.comp m.tendsto_atTop).mul l).add (B.comp m.tendsto_atTop)
    have g := (h.point s).comp m.tendsto_atTop
    simp only [Function.comp_def,e] at d g
    exact tendsto_nhds_unique d g
  · rintro ⟨p,r,rfl⟩
    obtain ⟨y,t,e⟩ := w.pull h r
    obtain ⟨s,_,φ,m,l⟩ := isCompact_Icc.tendsto_subseq t
    refine ⟨s,?_⟩
    have d := ((A.mul_const p).add B).comp m.tendsto_atTop
    have g := h.tends m l
    simp only [Function.comp_def,e] at d g
    exact tendsto_nhds_unique g d

theorem align (w : Copies K Y a b) (h : Close c Y) (k : IsCompact K) (p : K.Nontrivial) :
    ∃ (φ : ℕ → ℕ) (α δ : ℕ → ℂ), StrictMono φ ∧
      Tendsto α atTop (𝓝 1) ∧ Tendsto δ atTop (𝓝 0) ∧
      Copies (Set.range (pos c)) (Y ∘ φ) α δ := by
  obtain ⟨φ,u,v,g,A,B⟩ := w.limit h p
  have e := (w.subseq φ).range_eq (h.subseq g) k A B
  have nu : u≠0 := by
    intro z
    have d (s) : pos c s=v := by
      obtain ⟨x,_,ex⟩ := (show pos c s∈hom u v '' K from e ▸ Set.mem_range_self s)
      simpa [hom,z] using ex.symm
    obtain ⟨t,r⟩ := distinct c
    exact r ((d t).trans (d 0).symm)
  let α := fun n => a (φ n)/u
  have ta : Tendsto α atTop (𝓝 1) := by simpa only [div_self nu,Function.comp_apply,α] using A.div_const u
  refine ⟨φ,α,fun n => b (φ n)-α n*v,g,ta,?_,fun n => ?_⟩
  · simpa only [one_mul,sub_self,Function.comp_apply] using B.sub (ta.mul_const v)
  · rw [Function.comp_apply,w,e,Set.image_image]
    apply Set.image_congr
    intro x _
    dsimp only [hom,α]
    field_simp
    ring

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.Copies.limit
#print axioms ClosedSimilarity.ShapeMoments.Images.Copies.range_eq
#print axioms ClosedSimilarity.ShapeMoments.Images.align
