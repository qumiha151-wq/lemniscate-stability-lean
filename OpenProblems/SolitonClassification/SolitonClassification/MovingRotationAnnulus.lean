import SolitonClassification.RationalSeamAnnulusLimit

noncomputable section
open Set Metric Filter Complex ClosedSimilarity.SixfoldSector
open scoped Topology
namespace ClosedSimilarity.MovingRotationAnnulus
open ClosedSimilarity.SeamAnnulus

private theorem on_ray (w : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ u : ℂ, ‖u‖ = r ∧ dist w u = |‖w‖-r| := by
  refine ⟨(r:ℂ)*phase w.arg,by simp [phase,abs_of_nonneg hr],?_⟩
  calc
    dist w ((r:ℂ)*phase w.arg) = dist ((‖w‖:ℂ)*phase w.arg) ((r:ℂ)*phase w.arg) := by
      rw [show (‖w‖:ℂ)*phase w.arg=w from Complex.norm_mul_exp_arg_mul_I _]
    _ = |‖w‖-r| := by
      rw [dist_eq_norm,←sub_mul,norm_mul,show ‖phase w.arg‖=1 by simp [phase],mul_one,
        ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

private theorem approximate_annulus {a b c d : ℝ} (c0 : 0≤c) (cd : c≤d)
    {w : ℂ} (hw : w ∈ annulus a b) :
    ∃ u ∈ annulus c d, dist w u ≤ max |a-c| |b-d| := by
  have h := hw.1
  have j := hw.2
  by_cases low : ‖w‖ < c
  · obtain ⟨u,hu,dist⟩ := on_ray w c0
    refine ⟨u,show ‖u‖ ∈ Icc c d by rw [hu]; exact ⟨le_rfl,cd⟩,?_⟩
    rw [dist,abs_of_neg (sub_neg.mpr low)]
    exact (by linarith [neg_abs_le (a-c)] : -(‖w‖-c) ≤ |a-c|).trans (le_max_left ..)
  by_cases high : d < ‖w‖
  · obtain ⟨u,hu,dist⟩ := on_ray w (c0.trans cd)
    refine ⟨u,show ‖u‖ ∈ Icc c d by rw [hu]; exact ⟨cd,le_rfl⟩,?_⟩
    rw [dist,abs_of_pos (sub_pos.mpr high)]
    exact (by linarith [le_abs_self (b-d)] : ‖w‖-d ≤ |b-d|).trans (le_max_right ..)
  exact ⟨w,⟨le_of_not_gt low,le_of_not_gt high⟩,by
    rw [dist_self]
    exact (abs_nonneg _).trans (le_max_left ..)⟩

theorem annulus_distance_le {a b c d : ℝ} (a0 : 0≤a) (ab : a≤b)
    (c0 : 0≤c) (cd : c≤d) :
    hausdorffDist (annulus a b) (annulus c d) ≤ max |a-c| |b-d| := by
  apply hausdorffDist_le_of_mem_dist ((abs_nonneg _).trans (le_max_left ..))
  · intro w hw
    exact approximate_annulus c0 cd hw
  · intro w hw
    simpa only [abs_sub_comm c a,abs_sub_comm d b] using approximate_annulus a0 ab hw

private theorem finite_between {a b c d : ℝ} (a0 : 0≤a) (ab : a≤b)
    (c0 : 0≤c) (cd : c≤d) :
    hausdorffEDist (annulus a b) (annulus c d) ≠ ⊤ := by
  have ne {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : (annulus u v).Nonempty := by
    refine ⟨(u:ℂ),?_⟩
    change ‖(u:ℂ)‖∈Icc u v
    simpa [abs_of_nonneg hu] using (show u∈Icc u v from ⟨le_rfl,huv⟩)
  have bd (u v : ℝ) : Bornology.IsBounded (annulus u v) :=
    (isBounded_closedBall (x:=(0:ℂ)) (r:=v)).subset fun w hw => by
      simpa using (show ‖w‖≤v from hw.2)
  exact hausdorffEDist_ne_top_of_nonempty_of_bounded (ne a0 ab) (ne c0 cd) (bd a b) (bd c d)

theorem tendsto_moving_annulus {S : ℕ → Set ℂ} {a b : ℕ → ℝ} {q : ℕ → ℕ}
    {A B : ℝ} (A0 : 0≤A) (AB : A≤B)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hq : Tendsto (fun n => (q n:ℝ)) atTop atTop)
    (ordered : ∀ n, 0≤a n ∧ a n≤b n)
    (grid : ∀ n, hausdorffDist (S n) (annulus (a n) (b n)) ≤ Real.pi*b n/q n) :
    Tendsto (fun n => hausdorffDist (S n) (annulus A B)) atTop (𝓝 0) := by
  have times := ((tendsto_const_nhds (x:=Real.pi)).mul hb).mul (tendsto_inv_atTop_zero.comp hq)
  have radii := ((ha.sub (tendsto_const_nhds (x:=A))).abs).max
    ((hb.sub (tendsto_const_nhds (x:=B))).abs)
  have value : Tendsto (fun n => Real.pi*b n/q n+max |a n-A| |b n-B|) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using times.add radii
  apply squeeze_zero' (Eventually.of_forall fun _ => hausdorffDist_nonneg) _ value
  apply Eventually.of_forall
  intro n
  have H := ordered n
  exact (hausdorffDist_triangle' (s:=S n) (finite_between H.1 H.2 A0 AB)).trans
    (add_le_add (grid n) (annulus_distance_le H.1 H.2 A0 AB))

end ClosedSimilarity.MovingRotationAnnulus

#print axioms ClosedSimilarity.MovingRotationAnnulus.tendsto_moving_annulus
