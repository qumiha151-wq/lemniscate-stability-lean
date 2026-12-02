import SolitonClassification.StripArclengthDomain
import Mathlib.Algebra.Order.Round

noncomputable section
open Complex Set Filter
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip

private def shift (v z : ℂ) (n : ℤ) : ℂ := z+n*v

private theorem shift_im (v z : ℂ) (n : ℤ) : (shift v z n).im=z.im+n*v.im := by
  simp [shift,mul_im]

private theorem shifted_into {H:ℝ} {v:ℂ} (nv : v.im≠0) (short : |v.im|/2<H) (z:ℂ) :
    ∃n:ℤ,shift v z n∈strip H := by
  let t:=z.im/v.im
  refine ⟨-round t,?_⟩
  change |(shift _ _ _).im|<H
  rw [shift_im,Int.cast_neg]
  have key : z.im+ -(round t:ℝ)*v.im=(t-round t)*v.im := by
    dsimp [t]
    field_simp
    ring
  rw [key,abs_mul]
  have bound := mul_le_mul_of_nonneg_right (abs_sub_round t) (abs_nonneg v.im)
  linarith

private theorem shift_compatible {H:ℝ} {v:ℂ} {f:ℂ→ℂ}
    (step : ∀z∈strip H,z+v∈strip H → f (z+v)=f z) (z:ℂ) {i j:ℤ}
    (hi:shift v z i∈strip H) (hj:shift v z j∈strip H) :
    f (shift v z i)=f (shift v z j) := by
  have between {p q r:ℤ} (pq:p≤q) (qr:q≤r) (hp:shift v z p∈strip H)
      (hr:shift v z r∈strip H) : shift v z q∈strip H := by
    change |(shift _ _ _).im|<H at hp hr ⊢
    rw [shift_im,abs_lt] at hp hr ⊢
    have pq' : (p:ℝ)≤q := by exact_mod_cast pq
    have qr' : (q:ℝ)≤r := by exact_mod_cast qr
    rcases le_total 0 v.im with pos|neg
    · exact ⟨by linarith only [hp.1,mul_le_mul_of_nonneg_right pq' pos],
             by linarith only [hr.2,mul_le_mul_of_nonneg_right qr' pos]⟩
    · exact ⟨by linarith only [hr.1,mul_le_mul_of_nonpos_right qr' neg],
             by linarith only [hp.2,mul_le_mul_of_nonpos_right pq' neg]⟩
  have go (p:ℤ) (a:shift v z p∈strip H) (n:ℕ) (b:shift v z (p+n)∈strip H) :
      f (shift v z p)=f (shift v z (p+n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have mid := between (q:=p+n) (by omega) (by omega) a b
      have ss : shift v z (p+(n+1:ℕ))=shift v z (p+n)+v := by
        simp [shift,add_mul]
        ring
      rw [ss] at b ⊢
      exact (ih mid).trans (step _ mid b).symm
  have forward (p q:ℤ) (le:p≤q) (a:shift v z p∈strip H) (b:shift v z q∈strip H) :
      f (shift v z p)=f (shift v z q) := by
    obtain ⟨n,hn⟩ : ∃n:ℕ,q=p+n := ⟨(q-p).toNat,by omega⟩
    subst q
    exact go p a n b
  exact (le_total i j).elim (fun h=>forward i j h hi hj) (fun h=>(forward j i h hj hi).symm)

/-- Transfer one meromorphic strip over all its overlapping integral translates. -/
theorem periodic_strip_extension {H:ℝ} {v:ℂ} {f:ℂ→ℂ} (nv : v.im≠0) (short:|v.im|/2<H)
    (mf:MeromorphicOn f (strip H))
    (step:∀z∈strip H,z+v∈strip H → f (z+v)=f z) :
    ∃F:ℂ→ℂ,Meromorphic F ∧ Function.Periodic F v ∧ ∀z∈strip H,F=ᶠ[𝓝 z] f := by
  choose n hn using shifted_into nv short
  let F (z:ℂ) := f (shift v z (n z))
  have loc (z:ℂ) (j:ℤ) (good:shift v z j∈strip H) :
      F=ᶠ[𝓝 z] fun u=>f (shift v u j) := by
    have ct : Continuous fun u=>shift v u j := continuous_id.add continuous_const
    filter_upwards [ct.continuousAt.tendsto.eventually ((isOpen_strip H).mem_nhds good)] with u hu
    exact shift_compatible step u (hn u) hu
  refine ⟨F,fun z=>?_,fun z=>?_,fun z hz=>?_⟩
  · have ca : AnalyticAt ℂ (fun u=>shift v u (n z)) z := analyticAt_id.add analyticAt_const
    have cm := (mf _ (hn z)).comp_analyticAt (g:=fun u=>shift v u (n z)) ca
    exact cm.congr ((loc z (n z) (hn z)).symm.filter_mono nhdsWithin_le_nhds)
  · have slide : shift v (z+v) (n z-1)=shift v z (n z) := by
      simp [shift,sub_mul]
    have good : shift v (z+v) (n z-1)∈strip H := slide ▸ hn z
    exact (loc (z+v) (n z-1) good).eq_of_nhds.trans (congrArg f slide)
  · simpa [shift] using loc z 0 (by simpa [shift] using hz)
end ClosedSimilarity.CurvatureStrip
