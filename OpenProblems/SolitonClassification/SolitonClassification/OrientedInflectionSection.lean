import SolitonClassification.SmoothClosedDeterminant

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ClosedSimilarity.InflectionSection
open ScalarReconstruction JetSampling IntrinsicRecognition

private theorem right_negative {f : ℝ→ℝ} {s : ℝ} (m : ℕ) (hf : ContDiff ℝ ∞ f)
    (zero : ∀i<m,iteratedDeriv i f s=0) (lead : iteratedDeriv m f s<0) :
    ∀ᶠ t in 𝓝[>] s,f t≤0 := by
  have lim:=normalized_curvature_tendsto f s m hf zero
  have hn : iteratedDeriv m f s/(m.factorial : ℝ)<0:=div_neg_of_neg_of_pos lead (by positivity)
  have incl : 𝓝[>] s ≤ 𝓝[≠] s:=nhdsWithin_mono _ (fun _ h=>ne_of_gt h)
  filter_upwards [(lim.eventually (eventually_lt_nhds hn)).filter_mono incl,self_mem_nhdsWithin] with t neg ht
  have d : 0<(t-s)^m:=pow_pos (sub_pos.mpr (show s<t from ht)) _
  exact (neg_of_div_neg_left neg d.le).le

private theorem left_positive_square {f : ℝ→ℝ} {s : ℝ} (hf : ContDiff ℝ ∞ f)
    (zero : ∀i<2,iteratedDeriv i f s=0) (lead : 0 < iteratedDeriv 2 f s) :
    ∀ᶠ t in 𝓝[<] s,0<f t := by
  have lim:=normalized_curvature_tendsto f s 2 hf zero
  have hn : 0 < iteratedDeriv 2 f s/((2:ℕ).factorial : ℝ):=by positivity
  have incl : 𝓝[<] s ≤ 𝓝[≠] s:=nhdsWithin_mono _ (fun _ h=>ne_of_lt h)
  filter_upwards [(lim.eventually (eventually_gt_nhds hn)).filter_mono incl,self_mem_nhdsWithin] with t pos ht
  have d : 0<(t-s)^2:=sq_pos_of_ne_zero (sub_ne_zero.mpr (show t≠s from ne_of_lt ht))
  exact (div_pos_iff.mp pos).elim (fun p=>p.1) (fun p=>(not_lt_of_ge d.le p.2).elim)

/-- Every noncircular positive-period solution of nonnegative pitch meets
the increasing inflection section, even if some of its zeros are multiple. -/
theorem upward {a b L : ℝ} (u : PeriodicSupportProfile a b L) (hL : 0<L)
    (hb : 0≤b) (non : ∃s t,u.k s≠u.k t) : ∃s,u.k s=0 ∧ 0<u.v s := by
  have ha:=u.dilation_pos hL
  have hk:=(coordinates_smooth u).1
  obtain ⟨x,nx⟩ : ∃x,u.k x<0 := by
    by_contra! h
    have flat:=u.curvature_constant_of_nonneg ha hL h
    obtain ⟨r,t,ne⟩:=non
    exact ne ((flat r).trans (flat t).symm)
  obtain ⟨z,pz⟩ : ∃z,0<u.k z := by
    by_contra! h
    have flat:=u.curvature_constant_of_nonpos ha hL h
    obtain ⟨r,t,ne⟩:=non
    exact ne ((flat r).trans (flat t).symm)
  obtain ⟨y,hy,e⟩:=u.periodic_k.exists_mem_Ico hL z x
  have py : 0<u.k y := e ▸ pz
  by_contra! no
  have closed : IsClosed {t | u.k t≤0} := isClosed_le hk.continuous continuous_const
  have full := (closed.inter (isClosed_Icc (a:=x) (b:=y))).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset nx.le (by
    intro s hs past
    have ks : u.k s≤0:=past ⟨hs.1,le_rfl⟩
    by_cases eq : u.k s=0
    · have xs : x<s:=lt_of_le_of_ne hs.1 (fun h=>by subst s; exact nx.ne eq)
      have left : ∀ᶠ t in 𝓝[<] s,u.k t≤0 := by
        filter_upwards [(eventually_gt_nhds xs).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t xt ts
        exact past ⟨xt.le,(show t<s from ts).le⟩
      have v:=no s eq
      have v' : iteratedDeriv 1 u.k s=u.v s := by simpa using (u.dk s).deriv
      by_cases vz : u.v s=0
      · have one : iteratedDeriv 1 u.k s=0:=v'.trans vz
        have two (i : ℕ) (hi : i<2) : iteratedDeriv i u.k s=0 := by
          interval_cases i
          · exact eq
          · exact one
        rcases lt_trichotomy (iteratedDeriv 2 u.k s) 0 with wn|wz|wp
        · exact right_negative 2 hk two wn
        · have three : iteratedDeriv 3 u.k s= -b := by
            simp [eval3,coordinate3,eq]
          have bn : b≠0 := by
            intro bz
            have j3 : sample u s 3=0 := three.trans (by rw [bz,neg_zero])
            have all:=constant_of_four_zero_jets u ha s eq one wz j3
            exact nx.ne (all x)
          apply right_negative 3 hk _ (three.trans_lt (neg_neg_of_pos (lt_of_le_of_ne hb bn.symm)))
          intro i hi
          interval_cases i
          · exact eq
          · exact one
          · exact wz
        · obtain ⟨t,lt0,gt0⟩:=(left.and (left_positive_square hk two wp)).exists
          exact False.elim ((not_lt_of_ge lt0) gt0)
      · apply right_negative 1 hk _ (v'.trans_lt (lt_of_le_of_ne v vz))
        intro i hi
        interval_cases i
        exact eq
    · exact (hk.continuous.continuousAt.eventually_lt_const (lt_of_le_of_ne ks eq)).filter_mono
        nhdsWithin_le_nhds |>.mono (fun _ ht=>ht.le))
  exact (not_lt_of_ge (full ⟨hy.1,le_rfl⟩)) py

def mirror {a b L : ℝ} (u : PeriodicSupportProfile a b L) :
    PeriodicSupportProfile a (-b) L where
  k:=fun s=> -u.k s
  v:=fun s=> -u.v s
  p:=fun s=> -u.p s
  q:=u.q
  dk:=fun s=>(u.dk s).neg
  dv:=fun s=>by apply (u.dv s).neg.congr_deriv; ring
  dp:=fun s=>by apply (u.dp s).neg.congr_deriv; ring
  dq:=fun s=>by apply (u.dq s).congr_deriv; ring
  periodic_k:=fun s=>congrArg Neg.neg (u.periodic_k s)
  periodic_v:=fun s=>congrArg Neg.neg (u.periodic_v s)
  periodic_p:=fun s=>congrArg Neg.neg (u.periodic_p s)
  periodic_q:=u.periodic_q

theorem downward {a b L : ℝ} (u : PeriodicSupportProfile a b L) (hL : 0<L)
    (hb : b≤0) (non : ∃s t,u.k s≠u.k t) : ∃s,u.k s=0 ∧ u.v s<0 := by
  obtain ⟨x,y,ne⟩:=non
  have neq : (mirror u).k x≠(mirror u).k y := fun e=>ne (neg_inj.mp e)
  obtain ⟨s,hk,hv⟩:=upward (mirror u) hL (neg_nonneg.mpr hb) ⟨x,y,neq⟩
  exact ⟨s,by simpa only [mirror,neg_eq_zero] using hk,by simpa only [mirror,neg_pos] using hv⟩

#print axioms upward
#print axioms downward
end ClosedSimilarity.InflectionSection
