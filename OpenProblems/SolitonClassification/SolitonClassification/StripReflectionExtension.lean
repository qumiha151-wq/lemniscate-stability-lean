import SolitonClassification.StripPolePeriod

noncomputable section
open Complex ComplexConjugate Set Filter
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip
open MeromorphicCurvature

private theorem join_germs (U V:Set ℂ) (ou:IsOpen U) (ov:IsOpen V) (f g:ℂ→ℂ)
    (eq:∀z∈U,z∈V→f z=g z) :
    ∃F:ℂ→ℂ,(∀z∈U,F=ᶠ[𝓝 z] f) ∧ ∀z∈V,F=ᶠ[𝓝 z] g := by
  classical
  let F (z:ℂ) := if z∈U then f z else g z
  refine ⟨F,fun z hz=>?_,fun z hz=>?_⟩
  · filter_upwards [ou.mem_nhds hz] with u hu
    simp [F,hu]
  · filter_upwards [ov.mem_nhds hz] with u hu
    by_cases inU:u∈U
    · simpa [F,inU] using eq u inU hu
    · simp [F,inU]

private theorem reflected_cover {H:ℝ} {x z:ℂ} (hx:x∈strip H)
    (hz:z∈strip (H+2*|x.im|)) :
    z∈strip H ∨ reflect x z∈strip H ∨ reflect (conj x) z∈strip H := by
  change |x.im|<H at hx
  change |z.im|<H+2*|x.im| at hz
  simp only [strip,mem_ofPred_eq,reflect,sub_im,two_mul,add_im,conj_im,abs_lt] at ⊢
  rcases le_or_gt 0 x.im with h|h
  · rw [abs_of_nonneg h] at hx hz
    rw [abs_lt] at hz
    grind
  · rw [abs_of_neg h] at hx hz
    rw [abs_lt] at hz
    grind

private theorem reflected_overlap {H:ℝ} {x z:ℂ} (h:reflect x z∈strip H)
    (hc:reflect (conj x) z∈strip H) : z∈strip H := by
  simp only [strip,mem_ofPred_eq,reflect,sub_im,two_mul,add_im,conj_im,abs_lt] at *
  constructor <;> linarith [h.1,h.2,hc.1,hc.2]

/-- Reflect once through each of a conjugate pair of odd centers. The union
of the three strips contains the original pole well inside its central half. -/
theorem enlarge_strip_at_pole {a b H:ℝ} {k:ℝ→ℝ} {x:ℂ} {f:ℂ→ℂ}
    (ap:0<a) (nf:MeromorphicNFOn f (strip H)) (hx:x∈strip H)
    (sing:¬AnalyticAt ℂ f x) (az:AnalyticAt ℂ f 0)
    (rep:∀s:ℝ,f (s:ℂ)=(k s:ℂ))
    (law:ordinaryResidual a b f=ᶠ[𝓝[≠] x] fun _=>0) :
    ∃F:ℂ→ℂ,MeromorphicOn F (strip (H+2*|x.im|)) ∧ ∀z∈strip H,F=ᶠ[𝓝 z] f := by
  let S:=strip H
  let U (u:ℂ):=reflect u ⁻¹' S
  let R (u z:ℂ):= -f (reflect u z)
  have hp : 0<H := (abs_nonneg x.im).trans_lt hx
  have oS : IsOpen S := isOpen_strip H
  have oU (u:ℂ) : IsOpen (U u) := oS.preimage (continuous_const.sub continuous_id)
  have reflectedMer (u z:ℂ) (hz:z∈U u) : MeromorphicAt (R u) z :=
    ((nf hz).meromorphicAt.comp_analyticAt (g:=reflect u) (analyticAt_const.sub analyticAt_id)).neg
  have one (z:ℂ) (hz:z∈S) (hu:z∈U x) : f z=R x z := strip_odd_reflection ap nf hx sing law z hz hu
  have cj {z:ℂ} (hz:z∈S) : conj z∈S := by simpa [S,strip] using hz
  have symm:=strip_conj hp nf az rep
  have two (z:ℂ) (hz:z∈S) (hu:z∈U (conj x)) : f z=R (conj x) z := by
    have mir : conj (reflect (conj x) z)=reflect x (conj z) := by simp [reflect,two_mul]
    have eq:=one (conj z) (cj hz) (show reflect x (conj z)∈S from mir ▸ cj hu)
    change f (conj z)= -f (reflect x (conj z)) at eq
    rw [←mir,symm z hz,symm _ hu] at eq
    simpa [R] using congrArg conj eq
  obtain ⟨G,gs,gu⟩:=join_germs S (U x) oS (oU x) f (R x) one
  obtain ⟨F,fg,fr⟩:=join_germs (S ∪ U x) (U (conj x)) (oS.union (oU x)) (oU _) G (R (conj x)) (by
    intro z hz hc
    have hs : z∈S := hz.elim id (fun h=>reflected_overlap h hc)
    exact (gs z hs).eq_of_nhds.trans (two z hs hc))
  have fs (z:ℂ) (h:z∈S) := (fg z (Or.inl h)).trans (gs z h)
  refine ⟨F,fun z hz=>?_,fs⟩
  rcases reflected_cover hx hz with h|h|h
  · exact (nf h).meromorphicAt.congr ((fs z h).symm.filter_mono nhdsWithin_le_nhds)
  · exact (reflectedMer x z h).congr (((fg z (Or.inr h)).trans (gu z h)).symm.filter_mono nhdsWithin_le_nhds)
  · exact (reflectedMer _ z h).congr ((fr z h).symm.filter_mono nhdsWithin_le_nhds)

end ClosedSimilarity.CurvatureStrip
#print axioms ClosedSimilarity.CurvatureStrip.enlarge_strip_at_pole
