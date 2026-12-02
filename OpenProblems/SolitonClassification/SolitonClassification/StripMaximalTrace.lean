import SolitonClassification.StripPoleSymmetry

noncomputable section
open Complex Set Filter
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip
open MeromorphicCurvature CurvatureContinuation

structure Represents (k:ℝ→ℝ) (H:ℝ) (f:ℂ→ℂ) : Prop where
  normal : MeromorphicNFOn f (strip H)
  axis : ∀s:ℝ,AnalyticAt ℂ f (s:ℂ)
  trace : ∀s:ℝ,f (s:ℂ)=(k s:ℂ)

def widths (k:ℝ→ℝ) := {H:ℝ | 0<H ∧ ∃f,Represents k H f}

theorem strip_mono {H K:ℝ} (le:H≤K) : strip H⊆strip K :=
  fun _ hz=>lt_of_lt_of_le hz le

theorem Represents.restrict {k:ℝ→ℝ} {H K:ℝ} {f:ℂ→ℂ} (rep:Represents k K f)
    (h:H≤K) : Represents k H f :=
  ⟨fun _ hz=>rep.normal (strip_mono h hz),rep.axis,rep.trace⟩

theorem Represents.unique {k:ℝ→ℝ} {H:ℝ} (hp:0<H) {f g:ℂ→ℂ}
    (rf:Represents k H f) (rg:Represents k H g) : EqOn f g (strip H) := by
  have germ : f=ᶠ[𝓝 (0:ℂ)] g := by
    apply ((by simpa using rf.axis 0 : AnalyticAt ℂ f 0).frequently_eq_iff_eventually_eq
      (by simpa using rg.axis 0 : AnalyticAt ℂ g 0)).mp
    by_contra! no
    obtain ⟨t,ht⟩:=((real_axis_punctured 0).eventually no).exists
    exact ht ((rf.trace t).trans (rg.trace t).symm)
  exact normalized_identity_on (strip_convex H).isPreconnected (fun _ hz=>rf.normal hz)
    (fun _ hz=>rg.normal hz) (by simpa [strip] using hp) germ

theorem Represents.common {k:ℝ→ℝ} {H K:ℝ} {f g:ℂ→ℂ} (rf:Represents k H f)
    (rg:Represents k K g) {z:ℂ} (hz:z∈strip H) (wz:z∈strip K) : f z=g z := by
  rcases le_total H K with le|le
  · have hp : 0<H := lt_of_le_of_lt (abs_nonneg _) hz
    exact rf.unique hp (rg.restrict le) hz
  · have kp : 0<K := lt_of_le_of_lt (abs_nonneg _) wz
    exact (rf.restrict le).unique kp rg wz

/-- Normalized continuations glue on the open strip at the supremum itself. -/
theorem maximal_strip_attained {k:ℝ→ℝ} (ne:(widths k).Nonempty) (bd:BddAbove (widths k)) :
    sSup (widths k)∈widths k := by
  classical
  let R:=sSup (widths k)
  obtain ⟨A,hA⟩:=ne
  have rp : 0<R := hA.1.trans_le (le_csSup bd hA)
  have chooseStrip (z:ℂ) (hz:z∈strip R) :
      ∃H:widths k,z∈strip H.1 := by
    obtain ⟨H,good,lt⟩:=exists_lt_of_lt_csSup (show (widths k).Nonempty from ⟨A,hA⟩) (show |z.im|<R from hz)
    exact ⟨⟨H,good⟩,lt⟩
  choose idx hi using chooseStrip
  choose ext he using fun H:widths k=>H.2.2
  let F (z:ℂ) := if hz:z∈strip R then ext (idx z hz) z else 0
  have agree (H:widths k) (z:ℂ) (hz:z∈strip H) : F z=ext H z := by
    have zr : z∈strip R := strip_mono (le_csSup bd H.2) hz
    simp only [F,dif_pos zr]
    exact (he _).common (he H) (hi z zr) hz
  have localEq (H:widths k) (z:ℂ) (hz:z∈strip H) : F=ᶠ[𝓝 z] ext H :=
    (show ∀ᶠ u in 𝓝 z,u∈strip H from (isOpen_strip H).mem_nhds hz).mono (fun u hu=>agree H u hu)
  let A':widths k:=⟨A,hA⟩
  have axisIn (s:ℝ) : (s:ℂ)∈strip A' := by simpa [strip,A'] using hA.1
  refine ⟨rp,F,⟨?_,?_,?_⟩⟩
  · intro z hz
    exact (meromorphicNFAt_congr (localEq (idx z hz) z (hi z hz))).mpr ((he _).normal (hi z hz))
  · intro s
    exact (analyticAt_congr (localEq A' s (axisIn s))).mpr ((he A').axis s)
  · intro s
    exact (agree A' s (axisIn s)).trans ((he A').trace s)

end ClosedSimilarity.CurvatureStrip
