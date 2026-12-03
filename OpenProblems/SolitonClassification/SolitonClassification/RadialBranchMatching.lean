import SolitonClassification.RadialTurnReflection

noncomputable section
open Set Filter
open scoped Topology
namespace ClosedSimilarity.RadialTurns
set_option backward.isDefEq.respectTransparency false
variable {a b L δ : ℝ} (u : PeriodicSupportProfile a b L)

def radiusSq (s : ℝ) := u.p s^2+u.q s^2

private theorem radius_derivative (s : ℝ) : HasDerivAt (radiusSq u) (2*u.q s) s := by
  convert! ((u.dp s).pow 2).add ((u.dq s).pow 2) using 1
  ring

private theorem match_deriv {f g : ℝ→ℝ} {f' g' s : ℝ} (hf : HasDerivAt f f' s)
    (hg : HasDerivAt g g' s) (eq : f=ᶠ[𝓝 s] g) : f'=g' :=
  hf.unique (hg.congr_of_eventuallyEq eq)

private theorem init_of_flat {f : ℝ→ℝ} (c : ContinuousOn f (Icc 0 δ))
    (h : ∀s∈Ioo 0 δ,HasDerivAt f 0 s) {s : ℝ} (hs : s∈Ioo 0 δ) : f s=f 0 := by
  obtain ⟨x,_,eq⟩ := exists_hasDerivAt_eq_slope f (fun _=>0) hs.1
    (c.mono (Icc_subset_Icc_right hs.2.le)) (fun t ht=>h t ⟨ht.1,ht.2.trans hs.2⟩)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp eq.symm).resolve_right (sub_ne_zero.mpr hs.1.ne'))

private theorem near {s : ℝ} (hs : s∈Ioo 0 δ) {f g : ℝ→ℝ}
    (h : ∀t∈Ioo 0 δ,f t=g t) : f=ᶠ[𝓝 s] g := by
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact h t ht

/-- On an actual pair of regular, opposite radial branches, curvature matching
implies normal-support matching. Neither periodicity nor a nondegenerate turn is used. -/
theorem normal_of_curvature_pairing {τ : ℝ→ℝ} (zero : τ 0=0)
    (cont : ContinuousOn τ (Icc 0 δ))
    (diff : ∀s∈Ioo 0 δ,DifferentiableAt ℝ τ s)
    (rad : ∀s∈Ioo 0 δ,radiusSq u s=radiusSq u (τ s))
    (curv : ∀s∈Ioo 0 δ,u.k s=u.k (τ s)) :
    ∀s∈Ioo 0 δ,u.p s=u.p (τ s) := by
  have c:=u.continuous_p
  have fc : ContinuousOn (fun s=>u.p s-u.p (τ s)) (Icc 0 δ) :=
    c.continuousOn.sub (c.comp_continuousOn cont)
  intro s hs
  have flat (r : ℝ) (hr : r∈Ioo 0 δ) : HasDerivAt (fun x=>u.p x-u.p (τ x)) 0 r := by
    have dτ:=(diff r hr).hasDerivAt
    have dr:=match_deriv (radius_derivative u r) ((radius_derivative u (τ r)).comp r dτ) (near hr rad)
    convert! (u.dp r).sub ((u.dp (τ r)).comp r dτ) using 1
    rw [curv r hr]
    linear_combination u.k (τ r)*dr/2
  have eq:=init_of_flat fc flat hs
  simpa only [zero,sub_self,sub_eq_zero] using eq

/-- Equal normal supports and radii on opposite branches force opposite
arclength phases and opposite tangential supports. -/
theorem arclength_of_normal_pairing {τ : ℝ→ℝ} (zero : τ 0=0)
    (cont : ContinuousOn τ (Icc 0 δ))
    (diff : ∀s∈Ioo 0 δ,DifferentiableAt ℝ τ s)
    (rad : ∀s∈Ioo 0 δ,radiusSq u s=radiusSq u (τ s))
    (normal : ∀s∈Ioo 0 δ,u.p s=u.p (τ s))
    (opposite : ∀s∈Ioo 0 δ,u.q s*u.q (τ s)<0) :
    ∀s∈Ioo 0 δ,τ s= -s ∧ u.q (τ s)= -u.q s := by
  have reflected (s : ℝ) (hs : s∈Ioo 0 δ) : u.q (τ s)= -u.q s := by
    have rr:=rad s hs
    dsimp only [radiusSq] at rr
    rw [normal s hs] at rr
    have eq : u.q (τ s)^2=u.q s^2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
    · have opp:=opposite s hs
      rw [h] at opp
      nlinarith [sq_nonneg (u.q s)]
    · exact h
  have fc : ContinuousOn (fun s=>τ s+s) (Icc 0 δ) := cont.add continuous_id.continuousOn
  have flat (s : ℝ) (hs : s∈Ioo 0 δ) : HasDerivAt (fun x=>τ x+x) 0 s := by
    have h:=(diff s hs).hasDerivAt
    have eq:=match_deriv (radius_derivative u s) ((radius_derivative u (τ s)).comp s h) (near hs rad)
    rw [reflected s hs] at eq
    have nz : u.q s≠0 := by intro z; simpa only [z,zero_mul,lt_self_iff_false] using opposite s hs
    have prod : u.q s*(deriv τ s+1)=0 := by linear_combination eq/2
    have hz:=(mul_eq_zero.mp prod).resolve_left nz
    convert! h.fun_add (hasDerivAt_id s) using 1
    exact hz.symm
  intro s hs
  have eq:=init_of_flat fc flat hs
  rw [zero,add_zero] at eq
  exact ⟨by linarith,reflected s hs⟩

private theorem local_pitch_zero (hδ : 0<δ)
    (ke : ∀s∈Ioo 0 δ,u.k (-s)=u.k s) (pe : ∀s∈Ioo 0 δ,u.p (-s)=u.p s)
    (qo : ∀s∈Ioo 0 δ,u.q (-s)= -u.q s) (nz : ∀s∈Ioo 0 δ,u.q s≠0) :
    b=0 ∧ u.v 0=0 := by
  have vo (s : ℝ) (hs : s∈Ioo 0 δ) : u.v (-s)= -u.v s := by
    have h:=match_deriv ((u.dk (-s)).comp s (hasDerivAt_id s).neg) (u.dk s) (near hs ke)
    linarith
  obtain ⟨s,hs,sd⟩:=exists_between hδ
  have h:=match_deriv ((u.dv (-s)).comp s (hasDerivAt_id s).neg) (u.dv s).neg (near ⟨hs,sd⟩ vo)
  rw [ke s ⟨hs,sd⟩,pe s ⟨hs,sd⟩,qo s ⟨hs,sd⟩] at h
  have prod : b*u.q s=0 := by linear_combination -h/2
  have vb : b=0 := (mul_eq_zero.mp prod).resolve_right (nz s ⟨hs,sd⟩)
  have eq : (fun x=>u.v (-x))=ᶠ[𝓝[>] 0] fun x=> -u.v x := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
    exact vo x hx
  have l : Tendsto (fun x=>u.v (-x)) (𝓝[>] 0) (𝓝 (u.v 0)) := by
    simpa only [Function.comp_def,neg_zero] using (u.continuous_v.comp continuous_neg).continuousAt.tendsto
      (x:=0) |>.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have r : Tendsto (fun x=> -u.v x) (𝓝[>] 0) (𝓝 (-u.v 0)) :=
    u.continuous_v.neg.continuousAt.continuousWithinAt
  exact ⟨vb,by linarith only [tendsto_nhds_unique (l.congr' eq) r]⟩

theorem rigidity_of_matching_radial_branches (hδ : 0<δ) {τ : ℝ→ℝ} (zero : τ 0=0)
    (cont : ContinuousOn τ (Icc 0 δ)) (diff : ∀s∈Ioo 0 δ,DifferentiableAt ℝ τ s)
    (rad : ∀s∈Ioo 0 δ,radiusSq u s=radiusSq u (τ s))
    (curv : ∀s∈Ioo 0 δ,u.k s=u.k (τ s))
    (opposite : ∀s∈Ioo 0 δ,u.q s*u.q (τ s)<0) (q0 : u.q 0=0) :
    b=0 ∧ u.v 0=0 ∧ (∀s∈Ioo 0 δ,τ s= -s) ∧
    ∀s,u.k (-s)=u.k s ∧ u.v (-s)= -u.v s ∧ u.p (-s)=u.p s ∧ u.q (-s)= -u.q s := by
  have norm:=normal_of_curvature_pairing u zero cont diff rad curv
  have pair:=arclength_of_normal_pairing u zero cont diff rad norm opposite
  have key:=local_pitch_zero u hδ
    (fun s hs=>by simpa only [(pair s hs).1] using (curv s hs).symm)
    (fun s hs=>by simpa only [(pair s hs).1] using (norm s hs).symm)
    (fun s hs=>by simpa only [(pair s hs).1] using (pair s hs).2)
    (fun s hs e=>by simpa only [e,zero_mul,lt_self_iff_false] using opposite s hs)
  obtain ⟨rfl,v0⟩:=key
  exact ⟨rfl,v0,fun s hs=>(pair s hs).1,fun s=>by
    simpa only [mul_zero,zero_sub] using pure_turn_reflection u 0 v0 q0 s⟩

#print axioms rigidity_of_matching_radial_branches

/-- Equality of the geometric normal support on a pair of opposite radial
branches alone already forces the same global reflection. -/
theorem rigidity_of_matching_normal_support (hδ : 0<δ) {τ : ℝ→ℝ} (zero : τ 0=0)
    (cont : ContinuousOn τ (Icc 0 δ)) (diff : ∀s∈Ioo 0 δ,DifferentiableAt ℝ τ s)
    (rad : ∀s∈Ioo 0 δ,radiusSq u s=radiusSq u (τ s))
    (normal : ∀s∈Ioo 0 δ,u.p s=u.p (τ s))
    (opposite : ∀s∈Ioo 0 δ,u.q s*u.q (τ s)<0) (q0 : u.q 0=0) :
    b=0 ∧ u.v 0=0 ∧ (∀s∈Ioo 0 δ,τ s= -s) ∧
    ∀s,u.k (-s)=u.k s ∧ u.v (-s)= -u.v s ∧ u.p (-s)=u.p s ∧ u.q (-s)= -u.q s := by
  have pair:=arclength_of_normal_pairing u zero cont diff rad normal opposite
  apply rigidity_of_matching_radial_branches u hδ zero cont diff rad _ opposite q0
  intro s hs
  have deq:=match_deriv (u.dp s) ((u.dp (-s)).comp s (hasDerivAt_id s).neg)
    (near hs (fun r hr=>show u.p r=u.p (-r) from by simpa only [(pair r hr).1] using normal r hr))
  have qneg : u.q (-s)= -u.q s := by simpa only [(pair s hs).1] using (pair s hs).2
  rw [qneg] at deq
  have prod : (u.k s-u.k (-s))*u.q s=0 := by linear_combination -deq
  have nz : u.q s≠0 := by intro e; simpa only [e,zero_mul,lt_self_iff_false] using opposite s hs
  rw [(pair s hs).1]
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right nz)

#print axioms rigidity_of_matching_normal_support
end ClosedSimilarity.RadialTurns
