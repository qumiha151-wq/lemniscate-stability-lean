import SolitonClassification.PhysicalTwoPeriodBoundary

noncomputable section
open Complex Set Filter Metric
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip
open CurvatureContinuation

/-- Radius of a disk whose horizontal translates by one period cover the
open strip of half-width two periods. -/
def periodDiskRadius (L:ℝ) : ℝ := Real.sqrt 17*L/2

theorem periodDiskRadius_pos {L:ℝ} (lp:0<L) : 0<periodDiskRadius L := by
  unfold periodDiskRadius
  positivity

theorem periodize_real_disk {k:ℝ→ℝ} {L t:ℝ} (lp:0<L) (per:Function.Periodic k L)
    {g:ℂ→ℂ} (hol:AnalyticOnNhd ℂ g (ball (t:ℂ) (periodDiskRadius L)))
    (rep:∀s:ℝ,(s:ℂ)∈ball (t:ℂ) (periodDiskRadius L)→g (s:ℂ)=(k s:ℂ)) :
    ∃F:ℂ→ℂ,AnalyticOnNhd ℂ F (strip (2*L)) ∧ ∀s:ℝ,F (s:ℂ)=(k s:ℂ) := by
  let r:=periodDiskRadius L
  let x (n:ℤ):= t-n • L
  let D (n:ℤ):=ball ((x n:ℝ):ℂ) r
  let f (n:ℤ) (z:ℂ):=g (z+((n • L:ℝ):ℂ))
  have rp : 0<r := periodDiskRadius_pos lp
  have sq : r^2=17*L^2/4 := by
    dsimp [r,periodDiskRadius]
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    ring
  have transD (n:ℤ) (z:ℂ) : z∈D n ↔ z+((n • L:ℝ):ℂ)∈ball (t:ℂ) r := by
    change dist z ((t-n • L:ℝ):ℂ)<r ↔ _
    simp only [mem_ball,dist_eq_norm,Complex.ofReal_sub]
    rw [show z-((t:ℂ)-((n • L:ℝ):ℂ))=z+((n • L:ℝ):ℂ)-(t:ℂ) by ring]
  have af (n:ℤ) (z:ℂ) (hz:z∈D n) : AnalyticAt ℂ (f n) z := by
    have inner : AnalyticAt ℂ (fun u:ℂ=>u+((n • L:ℝ):ℂ)) z := analyticAt_id.add analyticAt_const
    exact AnalyticAt.comp (f:=fun u:ℂ=>u+((n • L:ℝ):ℂ)) (hol _ ((transD n z).mp hz)) inner
  have axis (n:ℤ) (s:ℝ) (hs:(s:ℂ)∈D n) : f n (s:ℂ)=(k s:ℂ) := by
    have mem:= (transD n (s:ℂ)).mp hs
    rw [←Complex.ofReal_add] at mem
    change g ((s:ℂ)+((n • L:ℝ):ℂ))=_
    rw [←Complex.ofReal_add,rep _ mem,per.zsmul n s]
  have cover (z:ℂ) (hz:z∈strip (2*L)) : ∃n:ℤ,z∈D n := by
    obtain ⟨n,hn,_⟩:=existsUnique_add_zsmul_mem_Ico lp z.re (t-L/2)
    refine ⟨n,?_⟩
    change dist z ((x n:ℝ):ℂ)<r
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) rp.le).mp
    have re : |z.re-x n|≤L/2 := by
      apply abs_le.mpr
      dsimp [x]
      constructor <;> linarith [hn.1,hn.2]
    change |z.im|<2*L at hz
    have rs : (z.re-x n)^2≤(L/2)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) re 2
    have ims : z.im^2<(2*L)^2 := by simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg _) (by positivity : 0≤2*L)).mpr hz
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq]
    simp only [sub_re,ofReal_re,sub_im,ofReal_im,sub_zero]
    nlinarith only [rs,ims]
  have common {n m:ℤ} {z:ℂ} (hn:z∈D n) (hm:z∈D m) : f n z=f m z := by
    have realMem (i:ℤ) (h:z∈D i) : (z.re:ℂ)∈D i := by
      change dist (z.re:ℂ) ((x i:ℝ):ℂ)<r
      rw [isometry_ofReal.dist_eq,Real.dist_eq]
      change dist z ((x i:ℝ):ℂ)<r at h
      rw [dist_eq_norm] at h
      simpa only [sub_re,ofReal_re] using (abs_re_le_norm (z-((x i:ℝ):ℂ))).trans_lt h
    have wn:=realMem n hn
    have wm:=realMem m hm
    have eq0 : f n=ᶠ[𝓝 (z.re:ℂ)] f m := by
      apply ((af n _ wn).frequently_eq_iff_eventually_eq (af m _ wm)).mp
      by_contra! no
      have near : ∀ᶠ u in 𝓝 (z.re:ℂ),u∈D n ∩ D m :=
        (isOpen_ball.inter isOpen_ball).mem_nhds ⟨wn,wm⟩
      obtain ⟨s,neq,ins⟩:=((real_axis_punctured z.re).eventually
        (no.and (near.filter_mono nhdsWithin_le_nhds))).exists
      exact neq ((axis n s ins.1).trans (axis m s ins.2).symm)
    exact normalized_identity_on ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      (fun u hu=>(af n u hu.1).meromorphicNFAt) (fun u hu=>(af m u hu.2).meromorphicNFAt)
      ⟨wn,wm⟩ eq0 ⟨hn,hm⟩
  classical
  let F (z:ℂ):=if hz:z∈strip (2*L) then f (cover z hz).choose z else 0
  have coinc (z:ℂ) (hz:z∈strip (2*L)) (n:ℤ) (hn:z∈D n) : F z=f n z := by
    simp only [F,dif_pos hz]
    exact common (cover z hz).choose_spec hn
  refine ⟨F,fun z hz=>?_,fun s=>?_⟩
  · obtain ⟨n,hn⟩:=cover z hz
    have near : ∀ᶠ u in 𝓝 z,u∈strip (2*L) ∩ D n :=
      ((isOpen_strip _).inter isOpen_ball).mem_nhds ⟨hz,hn⟩
    exact (analyticAt_congr (near.mono (fun u h=>coinc u h.1 n h.2))).mpr (af n z hn)
  · have h : (s:ℂ)∈strip (2*L) := by simpa [strip] using (by linarith : 0<2*L)
    obtain ⟨n,hn⟩:=cover _ h
    exact (coinc _ h n hn).trans (axis n s hn)

end ClosedSimilarity.CurvatureStrip
#print axioms ClosedSimilarity.CurvatureStrip.periodize_real_disk
