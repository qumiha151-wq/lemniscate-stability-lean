import SolitonClassification.StripBoundaryCharts

noncomputable section
open Complex ComplexConjugate Set Filter
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip
open MeromorphicCurvature CurvatureContinuation

private theorem box_agree {f u v:ℂ→ℂ} {H d c e:ℝ} (dp:0<d) (dh:d<H)
    (a:BoxExtends f H c d u) (b:BoxExtends f H e d v) {z:ℂ}
    (zc:z∈box c H d) (ze:z∈box e H d) : u z=v z := by
  let w:ℂ:=⟨z.re,H-d/2⟩
  have im : |w.im-H|<d := by change |H-d/2-H|<d;rw [abs_lt];constructor <;> linarith
  have wc : w∈box c H d:=⟨zc.1,im⟩
  have we : w∈box e H d:=⟨ze.1,im⟩
  have ws : w∈strip H := by change |H-d/2|<H;rw [abs_lt];constructor <;> linarith
  have near : ∀ᶠ t in 𝓝 w,t∈(box c H d∩box e H d)∩strip H :=
    (((box_open c H d).inter (box_open e H d)).inter (isOpen_strip H)).mem_nhds ⟨⟨wc,we⟩,ws⟩
  have eq : u=ᶠ[𝓝 w] v := near.mono (fun _ h=>(a.2 ⟨h.1.1,h.2⟩).trans (b.2 ⟨h.1.2,h.2⟩).symm)
  exact normalized_identity_on ((box_convex c H d).inter (box_convex e H d)).isPreconnected
    (fun _ h=>a.1 h.1) (fun _ h=>b.1 h.2) ⟨wc,we⟩ eq ⟨zc,ze⟩

theorem widen_from_boxes {k:ℝ→ℝ} {f:ℂ→ℂ} {H d:ℝ} (rep:Represents k H f)
    (dp:0<d) (dh:d<H) (charts:∀c:ℝ,∃g:ℂ→ℂ,BoxExtends f H c d g) :
    ∃F,Represents k (H+d) F := by
  classical
  choose g ng using charts
  let F (z:ℂ) := if z∈strip H then f z else if 0<z.im then g z.re z else conjugateTrace (g z.re) z
  have hp:=dp.trans dh
  have axisEq:=strip_conj hp rep.normal (by simpa using rep.axis 0) rep.trace
  have original {z:ℂ} (hz:z∈strip H) : F=ᶠ[𝓝 z] f :=
    (show ∀ᶠ t in 𝓝 z,t∈strip H from (isOpen_strip H).mem_nhds hz).mono (fun _ h=>if_pos h)
  have upper (c:ℝ) {z:ℂ} (hz:z∈box c H d) : F z=g c z := by
    have pos : 0<z.im := by linarith [(abs_lt.mp hz.2).1]
    by_cases orig:z∈strip H
    · exact (original orig).eq_of_nhds.trans ((ng c).2 ⟨hz,orig⟩).symm
    · change (if z∈strip H then f z else if 0<z.im then _ else _) = _
      rw [if_neg orig,if_pos pos]
      exact box_agree dp dh (ng z.re) (ng c) ⟨by simpa using dp,hz.2⟩ hz
  have lower (c:ℝ) {z:ℂ} (hz:conj z∈box c H d) : F z=conjugateTrace (g c) z := by
    have neg : z.im<0 := by
      have := (abs_lt.mp hz.2).1
      rw [conj_im] at this
      linarith
    by_cases orig:z∈strip H
    · have cs : conj z∈strip H := by simpa [strip] using orig
      have feq:=congrArg conj ((ng c).2 ⟨hz,cs⟩)
      change conj (g c (conj z))=conj (f (conj z)) at feq
      rw [axisEq z orig,conj_conj] at feq
      exact (original orig).eq_of_nhds.trans feq.symm
    · change (if z∈strip H then f z else if 0<z.im then _ else _) = _
      rw [if_neg orig,if_neg neg.not_gt]
      apply congrArg conj
      exact box_agree dp dh (ng z.re) (ng c) ⟨by simpa using dp,hz.2⟩ hz
  have inaxis (s:ℝ) : (s:ℂ)∈strip H := by simpa [strip] using hp
  refine ⟨F,⟨?_,fun s=>(analyticAt_congr (original (inaxis s))).mpr (rep.axis s),
    fun s=>(original (inaxis s)).eq_of_nhds.trans (rep.trace s)⟩⟩
  intro z hz
  by_cases orig:z∈strip H
  · exact (meromorphicNFAt_congr (original orig)).mpr (rep.normal orig)
  have bound := abs_lt.mp (show |z.im|<H+d from hz)
  have out : H≤|z.im| := le_of_not_gt orig
  by_cases pos : 0≤z.im
  · rw [abs_of_nonneg pos] at out
    have here : z∈box z.re H d :=
      ⟨by simpa using dp,abs_lt.mpr ⟨by linarith,by linarith [bound.2]⟩⟩
    have germ : F=ᶠ[𝓝 z] g z.re :=
      (show ∀ᶠ t in 𝓝 z,t∈box z.re H d from (box_open z.re H d).mem_nhds here).mono
        (fun _ ht=>upper _ ht)
    exact (meromorphicNFAt_congr germ).mpr ((ng _).1 here)
  · rw [abs_of_neg (lt_of_not_ge pos)] at out
    have here : conj z∈box z.re H d := by
      refine ⟨by simpa using dp,?_⟩
      rw [conj_im,abs_lt]
      constructor <;> linarith [bound.1]
    have germ : F=ᶠ[𝓝 z] conjugateTrace (g z.re) :=
      (show ∀ᶠ t in 𝓝 z,conj t∈box z.re H d from
        ((box_open z.re H d).preimage continuous_conj).mem_nhds here).mono (fun _ ht=>lower _ ht)
    exact (meromorphicNFAt_congr germ).mpr (conjugateTrace_normal ((ng _).1 here))

end ClosedSimilarity.CurvatureStrip
