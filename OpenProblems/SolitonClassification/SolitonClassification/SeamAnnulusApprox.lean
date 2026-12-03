import SolitonClassification.EquispacedCircleApprox
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
open Set Metric Complex ClosedSimilarity.SixfoldSector
namespace ClosedSimilarity.SeamAnnulus

def annulus (a b : ℝ) : Set ℂ := {w | ‖w‖∈Icc a b}

theorem annulus_hausdorff_le (S : Set ℂ) {a b : ℝ} (b0 : 0≤b)
    (q : ℕ) (hq : 0<q) (inside : S⊆annulus a b)
    (sweep : ∀r∈Icc a b,∃u∈S,‖u‖=r)
    (rot : ∀u∈S,∀j : Fin q,phase ((j.val:ℝ)*(2*Real.pi/q))*u∈S) :
    hausdorffDist S (annulus a b)≤Real.pi*b/q := by
  have bound : 0≤Real.pi*b/q := by positivity
  apply hausdorffDist_le_of_mem_dist bound
  · intro x hx
    exact ⟨x,inside hx,by simpa using bound⟩
  · intro w hw
    obtain ⟨u,hu,norm⟩:=sweep ‖w‖ hw
    obtain ⟨j,jd⟩:=equispaced_circle_approx q hq u w norm.symm
    refine ⟨_,rot u hu j,jd.trans ?_⟩
    gcongr
    exact norm ▸ hw.2

/-- A continuous arc joining an inner radius to an outer radius supplies
every intermediate radial level. The arclength orientation can be reversed. -/
theorem radii_swept_by_arc {z : ℝ → ℂ} {S : Set ℂ} {a b s t : ℝ}
    (st : s≤t) (c : ContinuousOn z (Icc s t))
    (arc : ∀x∈Icc s t,z x∈S)
    (ends : (‖z s‖≤a ∧ b≤‖z t‖) ∨ (‖z t‖≤a ∧ b≤‖z s‖)) :
    ∀r∈Icc a b,∃u∈S,‖u‖=r := by
  intro r hr
  have ct:=c.norm
  have hit : ∃x∈Icc s t,‖z x‖=r := by
    rcases ends with e|e
    · exact intermediate_value_Icc st ct ⟨e.1.trans hr.1,hr.2.trans e.2⟩
    · exact intermediate_value_Icc' st ct ⟨e.1.trans hr.1,hr.2.trans e.2⟩
  obtain ⟨x,hx,eq⟩:=hit
  exact ⟨z x,arc x hx,eq⟩

private def radial (w : ℂ) (r : ℝ) : ℂ := (r:ℂ)*phase w.arg

private theorem norm_radial (w : ℂ) {r : ℝ} (hr : 0≤r) : ‖radial w r‖=r := by
  simp [radial,phase,abs_of_nonneg hr]

private theorem dist_radial (w : ℂ) (r : ℝ) : dist w (radial w r)=|‖w‖-r| := by
  calc dist w (radial w r)=dist ((‖w‖:ℂ)*phase w.arg) ((r:ℂ)*phase w.arg) := by
        rw [show (‖w‖:ℂ)*phase w.arg=w from Complex.norm_mul_exp_arg_mul_I _];rfl
    _=|‖w‖-r| := by
      rw [dist_eq_norm,←sub_mul,norm_mul,show ‖phase w.arg‖=1 by simp [phase],mul_one,
        ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

theorem annulus_disk_hausdorff_le {a b R : ℝ} (a0 : 0≤a) (ab : a≤b) (R0 : 0≤R) :
    hausdorffDist (annulus a b) (closedBall (0:ℂ) R)≤max a |b-R| := by
  have nn : 0≤max a |b-R| := a0.trans (le_max_left ..)
  apply hausdorffDist_le_of_mem_dist nn
  · intro w hw
    by_cases inDisk : ‖w‖≤R
    · exact ⟨w,by simpa using inDisk,by simpa only [dist_self] using nn⟩
    · refine ⟨radial w R,?_,?_⟩
      · simp [mem_closedBall,norm_radial w R0]
      · rw [dist_radial,abs_of_nonneg (by linarith)]
        have upper : ‖w‖≤b := hw.2
        exact (by linarith [le_abs_self (b-R)] : ‖w‖-R≤|b-R|).trans (le_max_right ..)
  · intro w hw
    have ws : ‖w‖≤R := by simpa using hw
    by_cases low : ‖w‖<a
    · refine ⟨radial w a,?_,?_⟩
      · change ‖radial w a‖∈Icc a b
        rw [norm_radial w a0];exact ⟨le_rfl,ab⟩
      · rw [dist_radial,abs_of_nonpos (by linarith)]
        exact (by linarith [norm_nonneg w] : -(‖w‖-a)≤a).trans (le_max_left ..)
    · by_cases high : b<‖w‖
      · refine ⟨radial w b,?_,?_⟩
        · change ‖radial w b‖∈Icc a b
          rw [norm_radial w (a0.trans ab)];exact ⟨ab,le_rfl⟩
        · rw [dist_radial,abs_of_nonneg (by linarith)]
          exact (by linarith [neg_abs_le (b-R)] : ‖w‖-b≤|b-R|).trans (le_max_right ..)
      · exact ⟨w,⟨le_of_not_gt low,le_of_not_gt high⟩,by simpa only [dist_self] using nn⟩

theorem hausdorff_to_disk_le (S : Set ℂ) {a b R : ℝ} (a0 : 0≤a) (ab : a≤b) (R0 : 0≤R) :
    hausdorffDist S (closedBall (0:ℂ) R)≤hausdorffDist S (annulus a b)+max a |b-R| := by
  have ne : (annulus a b).Nonempty := ⟨(a:ℂ),by
    change ‖(a:ℂ)‖∈Icc a b
    simpa [abs_of_nonneg a0] using (show a∈Icc a b from ⟨le_rfl,ab⟩)⟩
  have bd : Bornology.IsBounded (annulus a b) :=
    (isBounded_closedBall (x:=(0:ℂ)) (r:=b)).subset fun w hw => by
      simpa using (show ‖w‖≤b from hw.2)
  have fin : hausdorffEDist (annulus a b) (closedBall (0:ℂ) R)≠⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded ne (nonempty_closedBall.mpr R0) bd isBounded_closedBall
  exact (hausdorffDist_triangle' (s:=S) fin).trans (add_le_add le_rfl (annulus_disk_hausdorff_le a0 ab R0))

end ClosedSimilarity.SeamAnnulus
#print axioms ClosedSimilarity.SeamAnnulus.annulus_hausdorff_le
#print axioms ClosedSimilarity.SeamAnnulus.hausdorff_to_disk_le
