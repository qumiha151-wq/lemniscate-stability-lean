import SolitonClassification.Preparation.Substitution

/-! # Separation of circular and noncircular limits -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

variable {M : ℝ} {p : Signature}

theorem band_estimate (h : Canonical p) (l : p 0≤M) :
    ‖p‖ ≤ jetCap (width M) ∧ 1≤width M*p 0 := by
  obtain ⟨m,a,rfl⟩ := realizes h.1 h.2.1
  have d := Marked.size_of_length a ((canonical_iff a).mp h).reduced l
  obtain ⟨k,_,w,_⟩ := jet_big d.one
  constructor
  · apply (pi_norm_le_iff_of_nonneg ((zero_le_one.trans d.one).trans k)).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · change |m.curve.period| ≤ _
      rw [abs_of_pos m.curve.period_pos]
      exact d.period.trans k
    · exact d.rot.trans k
    · exact (d.k 0).trans k
    · change |m.vx| ≤ _
      rw [←a.drift.1]
      exact (d.along 0).trans k
    · change |m.vy| ≤ _
      rw [←a.drift.2]
      have b : 0<width M := zero_lt_one.trans_le d.one
      exact (d.across 0).trans ((le_add_of_nonneg_right (by positivity)).trans w)
  · have t := mul_le_mul_of_nonneg_right d.recip m.curve.period_pos.le
    rw [inv_mul_cancel₀ m.curve.period_pos.ne'] at t
    exact t

theorem band_bounded (M : ℝ) :
    Bornology.IsBounded {p : Signature | Canonical p ∧ p 0≤M} := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : Signature)).mpr
    ⟨jetCap (width M),?_⟩
  intro q h
  rw [mem_closedBall,dist_zero_right]
  exact (band_estimate h.1 h.2).1

/-- Passing to a limit may lose the ordering of the marked points.
The period remains positive and the full return equation is preserved. -/
theorem band_limit (h : p∈closure {q : Signature | Canonical q ∧ q 0≤M}) :
    p∈Families.returns := by
  have c : Continuous residualSq := continuous_iff_continuousAt.mpr
    (fun y => (residual_analytic _ (mem_univ y)).continuousAt)
  have d : IsClosed {q : Signature | 0≤q 0 ∧ 1≤width M*q 0 ∧ residualSq q=0} := by
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (isClosed_eq c continuous_const))
    · exact isClosed_le (continuous_const (y:=(0:ℝ))) (continuous_apply 0)
    · exact isClosed_le (continuous_const (y:=(1:ℝ))) (continuous_const.mul (continuous_apply 0))
  have u : {q : Signature | Canonical q ∧ q 0≤M} ⊆
      {q : Signature | 0≤q 0 ∧ 1≤width M*q 0 ∧ residualSq q=0} :=
    fun _ v => ⟨v.1.1.le,(band_estimate v.1 v.2).2,v.1.2.1⟩
  obtain ⟨b,k,e⟩ := closure_minimal u d h
  refine ⟨b.lt_of_ne ?_,e⟩
  intro z
  rw [←z,mul_zero] at k
  exact zero_lt_one.not_ge k

def bend_sample (w : Signature × ℝ) := route w.1 (w.2*w.1 0) .k

theorem bend_sample_an : ContDiff ℝ ω bend_sample := by
  have e : ContDiff ℝ ω Families.normalized := by unfold Families.normalized;fun_prop
  exact contDiff_pi.mp (route_analytic.comp e) .k

theorem inflection_in_cycle (h : p∈Families.moving) :
    ∃ t∈Icc (0:ℝ) 1,bend_sample (p,t)=0 := by
  obtain ⟨m,a,rfl⟩ := realizes h.1.1 h.1.2
  have u := m.curve.period_pos
  obtain ⟨s,e⟩ := Marked.bend_zero (mt (equilibrium_iff a).mpr h.2)
  obtain ⟨t,j,d⟩ := m.curve.periodic_k.exists_mem_Ico₀ u s
  refine ⟨t/m.curve.period,⟨div_nonneg j.1 u.le,(div_le_one u).mpr j.2.le⟩,?_⟩
  change route m.signature (t/m.curve.period*m.curve.period) .k=0
  rw [div_mul_cancel₀ _ u.ne',from_anchor a]
  exact d.symm.trans e

/-- Every noncircular closed orbit has an inflection in one traversal.
Compactness of the normalized parameter interval preserves this witness
and rules out convergence to an equilibrium at positive period. -/
theorem limit_moving (h : p∈closure Families.moving) (b : p∈Families.returns) :
    p∈Families.moving := by
  have u : Families.moving ⊆ {q | Families.Clear bend_sample 0 1 0 q}ᶜ := by
    intro q e j
    obtain ⟨t,k,v⟩ := inflection_in_cycle e
    exact j t k v
  have r := closure_minimal u (Families.clear_open bend_sample_an 0 1 0).isClosed_compl h
  refine ⟨b,?_⟩
  intro e
  apply r
  obtain ⟨m,a,rfl⟩ := realizes b.1 b.2
  have k := (equilibrium_iff a).mp e
  have v : m.curve.k 0^4=2 := e.2.2
  intro t _ j
  change route m.signature (t*m.curve.period) .k=0 at j
  rw [from_anchor a] at j
  change m.curve.k (t*m.curve.period)=0 at j
  rw [k] at j
  rw [j] at v
  norm_num at v

theorem moving_limit {S : Set Signature} (h : p∈closure S)
    (i : ∀ q∈S,Canonical q ∧ q 0≤M) (z : ∀ q∈S,¬equilibrium q) :
    p∈Families.moving :=
  limit_moving (closure_mono (show S ⊆ Families.moving from
    fun q j => ⟨⟨(i q j).1.1,(i q j).1.2.1⟩,z q j⟩) h)
    (band_limit (M:=M) (closure_mono (fun q j => i q j) h))

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Families (cube)

/-- A local analytic readout forces the parameter derivative to be
injective. In full dimension it is surjective, so the image is open. -/
theorem full_box_open {d : ℕ} {A : Set (Space d)} {u v : Space d → Space d}
    (a : LocalMap u (cube d)) (b : LocalMap v A) (e : u '' cube d=A)
    (r : ∀ x∈cube d,v (u x)=x) : IsOpen A := by
  have m : MapsTo u (cube d) A := image_subset_iff.mp e.le
  refine isOpen_iff_mem_nhds.mpr ?_
  intro y j
  obtain ⟨x,i,rfl⟩ := e.ge j
  have h := a.opened (cube_open _) x i
  obtain ⟨g,k,t⟩ := b _ (m i)
  have w : Tendsto u (𝓝 x) (𝓝[A] (u x)) := by
    have q := (a.cont x i).tendsto_nhdsWithin m
    rw [(cube_open _).nhdsWithin_eq i] at q
    exact q
  have z : g ∘ u =ᶠ[𝓝 x] id := by
    filter_upwards [w.eventually t,(cube_open _).mem_nhds i] with p hp ip
    exact hp.trans (r p ip)
  have l := (k.differentiableAt.hasFDerivAt.comp x h.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜:=ℝ) x).congr_of_eventuallyEq z)
  have inv : Function.LeftInverse (fderiv ℝ g (u x)) (fderiv ℝ u x) :=
    fun p => DFunLike.congr_fun l p
  have surj := LinearMap.surjective_of_injective
    (f:=(fderiv ℝ u x).toLinearMap) inv.injective
  have smooth : ContDiffAt ℝ ω u x := h.contDiffAt
  have eq := (smooth.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr surj)
  rw [←eq,Filter.mem_map]
  exact Filter.mem_of_superset ((cube_open _).mem_nhds i) m

theorem Box.thin {n : ℕ} {A : Set (Space (n+1))} (b : Box (n+1) A)
    (h : interior A=∅) : Box n A := by
  obtain ⟨x,hx⟩ := b.nonempty
  obtain ⟨d,i,q⟩ := b
  by_cases k : d≤n
  · exact ⟨d,k,q⟩
  have t : d=n+1 := by omega
  subst d
  obtain ⟨u,v,a,c,e,r⟩ := q
  rw [(full_box_open a c e r).interior_eq] at h
  exact (notMem_empty x (h ▸ hx)).elim

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.band_estimate
#print axioms ClosedSimilarity.Preparation.band_bounded
#print axioms ClosedSimilarity.Preparation.band_limit
#print axioms ClosedSimilarity.Preparation.inflection_in_cycle
#print axioms ClosedSimilarity.Preparation.limit_moving
#print axioms ClosedSimilarity.Preparation.moving_limit
#print axioms ClosedSimilarity.Preparation.full_box_open
#print axioms ClosedSimilarity.Preparation.Box.thin
